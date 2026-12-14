import VerifiedTalmud.Catalog
/-! 4b:11–12. The first flag marks admission of part of the vessels, the second denial of other vessels. Admitting vessels and denying land is exempt; admitting part of the vessels and denying the rest obligates an oath. The first flag marks land, the second an admission. Land is not subject to the oath, so only a claim on movables brings it. -/
namespace Talmud.VesselsAndLandInTheOath
open Catalog

def paragraph11 : List String := ["מתיב", "מר", "זוטרא", "בריה", "דרב", "נחמן", "טענו", "כלים", "וקרקעות", "הודה", "בכלים", "וכפר", "בקרקעות", "הודה", "בקרקעות", "וכפר", "בכלים", "פטור", "הודה", "מקצת", "קרקעות", "פטור", "מקצת", "כלים", "חייב"]
def paragraph12 : List String := ["טעמא", "דכלים", "וקרקעות", "דקרקע", "לאו", "בת", "שבועה", "היא", "הא", "כלים", "וכלים", "דומיא", "דכלים", "וקרקעות", "חייב", "היכי", "דמי", "לאו", "דאמר", "ליה", "הילך", "וש\"מ", "הילך", "חייב"]

def words : List String := paragraph11 ++ paragraph12
abbrev oathOwed (admittedPartOfVessels deniedVessels : Bool) := admittedPartOfVessels && deniedVessels
abbrev oathOn (land admitted : Bool) := !land && admitted

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra-b-rav-nachman» then decide ((words.drop 1).take 5 = ["מר", "זוטרא", "בריה", "דרב", "נחמן"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «mar-zutra-b-rav-nachman» = true ∧
     (words.drop 22).take 3 = ["מקצת", "כלים", "חייב"]) ∧
    (oathOwed true true = true ∧ oathOwed false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a : Bool) :
    (inPassage «mar-zutra-b-rav-nachman» = true ∧
     (words.drop 28).take 5 = ["דקרקע", "לאו", "בת", "שבועה", "היא"]) ∧
    (oathOn true a = false ∧ oathOn false true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.VesselsAndLandInTheOath
