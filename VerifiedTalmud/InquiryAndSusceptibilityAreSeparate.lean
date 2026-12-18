import VerifiedTalmud.Catalog
/-! 20a:1–2. Rabbi Yohanan’s rule at 19b:14 continues here. This tests whether to treat the doubt as one about an answerable subject, before considering the domain. For the meat, assume the ordinary contact route. A report of impurity requires susceptibility even with contact established. -/
namespace Talmud.InquiryAndSusceptibilityAreSeparate
open Catalog

def paragraph1 : List String := ["נשאלין", "עליה", "אפילו", "בכלי", "המונח", "על", "גבי", "קרקע", "כדבר", "שיש", "בו", "דעת", "לישאל"]
def paragraph2 : List String := ["והבשר", "טמא", "האי", "בשר", "דאיתכשר", "במאי"]

def words : List String := paragraph1 ++ paragraph2
def context19bp14 : List String := ["משום", "דהוי", "ספק", "טומאה", "הבאה", "בידי", "אדם", "ואמר", "רבי", "יוחנן", "ספק", "טומאה", "הבאה", "בידי", "אדם"]
abbrev inquiry2080 (human capable : Bool) := human || capable
abbrev food2080 (susceptible contact : Bool) := susceptible && contact
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context19bp14.drop 8).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (h c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 13 = ["נשאלין", "עליה", "אפילו", "בכלי", "המונח", "על", "גבי", "קרקע", "כדבר", "שיש", "בו", "דעת", "לישאל"]) ∧
    (inquiry2080 h c ≠ c ↔ h = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases c <;> decide

theorem consequence (s c : Bool) :
    ((words.drop 13).take 6 = ["והבשר", "טמא", "האי", "בשר", "דאיתכשר", "במאי"]) ∧
    (food2080 s c = true → (s = true ∧ food2080 false c = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

end Talmud.InquiryAndSusceptibilityAreSeparate
