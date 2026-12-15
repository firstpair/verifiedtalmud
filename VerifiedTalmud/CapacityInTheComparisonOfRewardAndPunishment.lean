import VerifiedTalmud.Catalog
/-! 100b:2. Model the argument from the Isaiah passage by abstract natural units. These are a way to express sufficiency, without physical measurement. The analogy supplies strength separately for punishment and reward. Use each shortfall independently. -/
namespace Talmud.CapacityInTheComparisonOfRewardAndPunishment
open Catalog

def words : List String := ["במידת", "פורענות", "כתיב", "(ישעיהו", "סו,", "כד)", "ויצאו", "וראו", "בפגרי", "האנשים", "הפושעים", "בי", "כי", "תולעתם", "לא", "תמות", "ואשם", "לא", "תכבה", "והיו", "דראון", "לכל", "בשר", "והלא", "אדם", "מושיט", "אצבעו", "באור", "בעולם", "הזה", "מיד", "נכוה", "אלא", "כשם", "שנותן", "הקב\"ה", "כח", "ברשעים", "לקבל", "פורענותם", "כך", "נותן", "הקב\"ה", "כח", "בצדיקים", "לקבל", "טובתן:"]

abbrev sourceBook := «isaiah»
abbrev canReceive (ordinary supplied : Nat) (required : Nat) := required ≤ ordinary + supplied

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 3).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase (a b r : Nat) :
    (inPassage «isaiah» = true ∧
     (words.drop 23).take 9 = ["והלא", "אדם", "מושיט", "אצבעו", "באור", "בעולם", "הזה", "מיד", "נכוה"] ∧
     (words.drop 34).take 6 = ["שנותן", "הקב\"ה", "כח", "ברשעים", "לקבל", "פורענותם"]) ∧
    (canReceive a b r ↔ r - a ≤ b) := by
  refine ⟨by decide, ?_⟩
  unfold canReceive
  omega

theorem consequence (a p b r : Nat) :
    (inPassage «isaiah» = true ∧
     (words.drop 33).take 14 = ["כשם", "שנותן", "הקב\"ה", "כח", "ברשעים", "לקבל", "פורענותם", "כך", "נותן", "הקב\"ה", "כח", "בצדיקים", "לקבל", "טובתן:"]) ∧
    (canReceive a (p-a) p ∧ canReceive b (r-b) r) := by
  refine ⟨by decide, ?_⟩
  unfold canReceive
  omega

end Talmud.CapacityInTheComparisonOfRewardAndPunishment
