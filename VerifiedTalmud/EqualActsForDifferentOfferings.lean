import VerifiedTalmud.Catalog
/-! 41a:1. Compare the curtain and corners for the two offerings in Rabbi Yishmael’s argument. Let the number of additional innermost acts vary independently of the two shared counts. Represent the initial juxtaposition by a first implication. Permit its result to supply the premise of a subsequent a fortiori inference. This is a conditional account of the reported method. -/
namespace Talmud.EqualActsForDifferentOfferings
open Catalog

def words : List String := ["שהושוו", "מעשים", "למעשים"]
def context41ap3 : List String := ["וכי", "דבר", "הלמד", "בהיקש", "חוזר", "ומלמד", "בק\"ו", "אמר", "רב", "פפא", "קסבר", "תנא", "דבי", "רבי", "ישמעאל", "דבר", "הלמד", "בהיקש", "חוזר", "ומלמד", "בק\"ו"]
def context40bp11 : List String := ["אלא", "פר", "העלם", "דבר", "של", "צבור", "ושעיר", "של", "יום", "הכפורים", "והכי", "קאמר", "ומה", "במקום", "שלא", "הושוו", "קרבן", "לקרבן", "דהאי", "פר", "והאי", "שעיר", "הושוו", "מעשים", "למעשים", "למאי", "דכתב", "בהו", "מקום", "שהושוה", "קרבן", "לקרבן", "דהאי", "פר", "והאי", "פר", "אינו", "דין"]
def context41ap2 : List String := ["ואתא", "ליה", "פר", "יוה\"כ", "(נמי)", "לאת", "בדם", "וטבילה", "מפר", "כהן", "משיח", "ואתי", "ליה", "שעיר", "יוה\"כ", "משעירי", "עבודת", "כוכבים", "מק\"ו"]


def commonPart (curtain corners : Nat) := (curtain, corners)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((context41ap3.drop 14).take 1 = ["ישמעאל"]) else
  if p = «rav-pappa» then decide ((context41ap3.drop 8).take 2 = ["רב", "פפא"]) else
  false

theorem onlySharedActs (a b c d extra more : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (context40bp11.drop 18).take 4 = ["דהאי", "פר", "והאי", "שעיר"] ∧
     (context40bp11.drop 32).take 4 = ["דהאי", "פר", "והאי", "פר"] ∧
     (words.drop 0).take 3 = ["שהושוו", "מעשים", "למעשים"]) ∧
    (commonPart a b = commonPart c d → extra ≠ more → (a,b,extra) ≠ (c,d,more) ∧ a = c ∧ b = d) := by
  refine ⟨by decide, ?_⟩
  simp [commonPart] <;> omega

theorem twoStageInference (A B C : Prop) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rav-pappa» = true ∧
     (context41ap2.drop 11).take 8 = ["ואתי", "ליה", "שעיר", "יוה\"כ", "משעירי", "עבודת", "כוכבים", "מק\"ו"] ∧
     (words.drop 0).take 3 = ["שהושוו", "מעשים", "למעשים"]) ∧
    ((A → B) → (B → C) → (A → C)) := by
  refine ⟨by decide, ?_⟩
  intro juxtapose infer h
  exact infer (juxtapose h)

end Talmud.EqualActsForDifferentOfferings
