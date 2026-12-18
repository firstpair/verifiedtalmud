import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 9a:4. Take Rabbi Yehuda ben Beteira’s analogy as a premise without selecting a numbered namesake. Transfer only the consecrated status. Apply the analogy to test the consistency of accepting consecration of the offering alone. -/
namespace Talmud.TheFestivalOfferingAndTheSukka
open Catalog

def words : List String := ["ותניא", "רבי", "יהודה", "בן", "בתירה", "אומר", "כשם", "שחל", "שם", "שמים", "על", "החגיגה", "כך", "חל", "שם", "שמים", "על", "הסוכה", "שנאמר", "חג", "הסוכות", "שבעת", "ימים", "לה'", "מה", "חג", "לה'", "אף", "סוכה", "לה'"]

inductive Object where | festivalOffering | sukkah deriving DecidableEq
abbrev analogy (holy : Object → Prop) := holy .festivalOffering → holy .sukkah


def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-betera-(i)» then decide ((words.drop 1).take 5 = ["רבי", "יהודה", "בן", "בתירה", "אומר"]) else
  false

theorem textualCase (holy : Object → Prop) (h : analogy holy) (given : holy .festivalOffering) :
    (participant «rabbi-yehudah-b-betera-(i)» = true) ∧
    (((words.drop 1).take 17 = ["רבי", "יהודה", "בן", "בתירה", "אומר", "כשם", "שחל", "שם", "שמים", "על", "החגיגה", "כך", "חל", "שם", "שמים", "על", "הסוכה"]) ∧
    (holy .sukkah)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  exact h given

theorem consequence (holy : Object → Prop) :
    (participant «rabbi-yehudah-b-betera-(i)» = true) ∧
    (((words.drop 24).take 6 = ["מה", "חג", "לה'", "אף", "סוכה", "לה'"]) ∧
    (¬ (analogy holy ∧ holy .festivalOffering ∧ ¬ holy .sukkah))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  exact fun ⟨transfer, given, denied⟩ => denied (transfer given)

end Talmud.TheFestivalOfferingAndTheSukka
