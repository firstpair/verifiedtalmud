import VerifiedTalmud.Catalog
/-! 40b:1–2. If he admits part of the land he is exempt; part of the vessels he must swear. The flags mark admission of vessels and a claim of land alone. Land is not subject to an oath. -/
namespace Talmud.VesselsAndLandPartialAdmission
open Catalog

def paragraph1 : List String := ["הודה", "במקצת", "קרקעות", "פטור", "במקצת", "כלים", "חייב"]
def paragraph2 : List String := ["טעמא", "דכלים", "וקרקעות", "דקרקע", "לאו", "בת", "שבועה", "היא", "הא", "כלים", "וכלים", "דומיא", "דכלים", "וקרקעות", "חייב"]

def words : List String := paragraph1 ++ paragraph2
abbrev oathOwed (admittedVessels landOnly : Bool) : Bool := admittedVessels && !landOnly

theorem textualCase  :
    ((words.drop 0).take 7 = ["הודה", "במקצת", "קרקעות", "פטור", "במקצת", "כלים", "חייב"]) ∧
    (oathOwed false false = false ∧ oathOwed true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 10).take 5 = ["דקרקע", "לאו", "בת", "שבועה", "היא"]) ∧
    (oathOwed a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.VesselsAndLandPartialAdmission
