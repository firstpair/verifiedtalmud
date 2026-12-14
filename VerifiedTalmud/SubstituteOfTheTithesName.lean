import VerifiedTalmud.Catalog
/-! 13b:2–4. The first flag says whether the substitution is of the tithe’s name (an animal miscalled the tenth) rather than of its body; the second says whether the question is redemption rather than sacrifice. The name substitute is both sacrificed and redeemed; the body substitute is neither. The second flag says the animal is fit for the altar. Substitution of the body takes hold on fit and unfit animals alike; substitution of the name only on a fit one. The verse is expounded by Rabbi Yehuda HaNasi. -/
namespace Talmud.SubstituteOfTheTithesName
open Catalog

def paragraph2 : List String := ["רבי", "אומר", "למה", "יצאת", "מעשר", "מעתה", "לידון", "בתמורת", "שמו", "ובתמורת", "גופו"]
def paragraph3 : List String := ["לומר", "לך", "תמורת", "שמו", "קריבה", "תמורת", "גופו", "אינה", "קריבה", "תמורת", "שמו", "נגאלת", "תמורת", "גופו", "אינה", "נגאלת"]
def paragraph4 : List String := ["תמורת", "גופו", "חלה", "על", "דבר", "הראוי", "ועל", "דבר", "שאינו", "ראוי", "ותמורת", "שמו", "אינה", "חלה", "אלא", "על", "דבר", "הראוי", "בלבד"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev offeredAndRedeemed (ofName forRedemption : Bool) : Bool := ofName
abbrev takesHold (ofName fitAnimal : Bool) : Bool := !ofName || fitAnimal

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 3 = ["רבי", "אומר", "למה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 13).take 14 = ["תמורת", "שמו", "קריבה", "תמורת", "גופו", "אינה", "קריבה", "תמורת", "שמו", "נגאלת", "תמורת", "גופו", "אינה", "נגאלת"]) ∧
    (offeredAndRedeemed true r = true ∧ offeredAndRedeemed false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 27).take 10 = ["תמורת", "גופו", "חלה", "על", "דבר", "הראוי", "ועל", "דבר", "שאינו", "ראוי"]) ∧
    (takesHold false f = true ∧ takesHold true false = false ∧ takesHold true true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.SubstituteOfTheTithesName
