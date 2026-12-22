# ORDINAL_BORN.md

## Français

`OrdinalBorn/Theorem.lean` démontre :

```lean
theorem ordinal_born (pr : Principles N le) {h : Hist N} (E F : Ev N h)
    (hlt : ‖E.P (state N h)‖ < ‖F.P (state N h)‖) : le E F ∧ ¬ le F E
```

`E` et `F` sont deux événements copiables d'une même histoire `h`, sur des
régions éventuellement chevauchantes. `le` est une relation binaire quelconque.

**Prémisses** (`Principles`) : transitivité ; corrélation (deux événements de
régions disjointes ayant la même action sur l'état se valent) ; localité (une
porte sur une région disjointe ne change pas le rang) ; dominance stricte (sur
une même région, ajouter une composante non nulle élève strictement le rang).

**Hypothèses de cadre** : `RegisterNet` et une infinité de registres. Les
événements comparés sont *tous* les projecteurs locaux copiables, y compris ceux
qui ne sont pas enregistrés et ceux de bases incompatibles. C'est l'hypothèse
forte du résultat.

**Non supposé** : additivité, continuité, représentation réelle, complétude de
la relation, équivalence des événements de poids égaux.

**Non établi** : l'équivalence à poids égaux ; une échelle numérique ; la
comparaison entre histoires différentes ; la justification des quatre principes ;
le passage d'un rang à une probabilité. Aucune dérivation de Born depuis la seule
dynamique unitaire n'est revendiquée.

**Témoins** : `Model.net` (modèle concret sur `ℓ²`), `principles_nonvacuous`
(l'ordre des poids satisfait les prémisses), `principles_nontrivial` (la relation
totale les viole).

| Fichier | Rôle |
|---|---|
| `Principles` | cadre et prémisses |
| `ControlSwitch`, `Presentation`, `Load`, `Switch`, `Frame`, `Pairs`, `Cuts` | présentations et changement de contrôle |
| `Seed` | germe de dimension 8 |
| `Doubling` | gadget de doublement |
| `Rotation`, `Main` | itération et cas des familles à trois termes |
| `Theorem` | énoncé final, contraposée, témoins généraux |
| `Nonvacuity` | modèle concret |

## English

`OrdinalBorn/Theorem.lean` proves the statement displayed above. `E` and `F` are
two copyable events of one history `h`, on possibly overlapping regions, and `le`
is an arbitrary binary relation.

**Premises** (`Principles`): transitivity; correlation (two events on disjoint
regions with the same action on the state are equally ranked); locality (a gate
on a disjoint region leaves the rank unchanged); strict dominance (on one region,
adding a nonzero component strictly raises the rank).

**Setting assumptions**: `RegisterNet` and infinitely many registers. The events
compared are *all* copyable local projectors, including unrecorded ones and those
from incompatible bases. This is the strong assumption of the result.

**Not assumed**: additivity, continuity, a real representation, completeness of
the relation, equivalence of equal-weight events.

**Not established**: equivalence at equal weight; a numerical scale; comparison
between different histories; a justification of the four principles; the step from
a ranking to a probability. No derivation of Born from unitary dynamics alone is
claimed.

**Witnesses**: `Model.net` (concrete model on `ℓ²`), `principles_nonvacuous` (the
order of weights satisfies the premises), `principles_nontrivial` (the total
relation violates them).

The table above gives the role of each file.
