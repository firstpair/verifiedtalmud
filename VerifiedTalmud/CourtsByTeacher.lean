import VerifiedTalmud.Catalog

namespace Talmud.CourtsByTeacher
open Catalog

/- SOURCE: Sanhedrin 32b:8.
MODELING: Treat the two examples as destination constraints conditional on whom one follows. For a single trip assume that Lod and Beror Hayil cannot both be the destination. This does not rank the two courts. -/

def lodCase (p : Person) (eliezerCourt : Prop) (lod : Prop) := p=Person.eliezer ∧ (eliezerCourt → lod)

def brorCase (p : Person) (zakkaiCourt : Prop) (bror : Prop) := p=«rabban-yochanan-b-zakkai» ∧ (zakkaiCourt → bror)

def exclusive (lod : Prop) (bror : Prop) := ¬(lod ∧ bror)

theorem noSingleCompulsoryDestination (eliezerCourt : Prop) (zakkaiCourt : Prop) (lod : Prop) (bror : Prop) : lodCase Person.eliezer eliezerCourt lod → brorCase «rabban-yochanan-b-zakkai» zakkaiCourt bror → exclusive lod bror → ¬(eliezerCourt ∧ zakkaiCourt) := by
  unfold lodCase brorCase exclusive at *
  grind

theorem identificationRequiresCoverage (eliezerCourt : Prop) (zakkaiCourt : Prop) (lod : Prop) (bror : Prop) : lodCase Person.eliezer eliezerCourt lod → brorCase «rabban-yochanan-b-zakkai» zakkaiCourt bror → exclusive lod bror → eliezerCourt ∨ zakkaiCourt → (lod ↔ eliezerCourt) ∧ (bror ↔ zakkaiCourt) := by
  unfold lodCase brorCase exclusive at *
  grind

end Talmud.CourtsByTeacher
