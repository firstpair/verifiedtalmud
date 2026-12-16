import VerifiedTalmud.Catalog
/-! 116a:5–8. The comparison takes Noah as whole, since the contrary reading would exclude whole animals. Even a fertile tereifa fails this comparison. A companion might be incapable of reproduction. Among otherwise comparable animals the seed requirement distinguishes exactly this case. -/
namespace Talmud.NoahsCompanionsAndPreservingSeed
open Catalog

def paragraph5 : List String := ["הניחא", "למ\"ד", "טריפה", "אינה", "יולדת", "אלא", "למ\"ד", "טריפה", "יולדת", "מאי", "איכא", "למימר", "האמר", "קרא", "אתך", "בדומין", "לך"]
def paragraph6 : List String := ["ודילמא", "נח", "גופיה", "טריפה", "הוה", "תמים", "כתיב", "ביה", "ודילמא", "תמים", "בדרכיו", "צדיק", "כתיב", "ביה"]
def paragraph7 : List String := ["ודילמא", "תמים", "בדרכיו", "צדיק", "במעשיו", "אי", "סלקא", "דעתך", "דנח", "גופיה", "טריפה", "הוה", "מי", "קאמר", "ליה", "לנח", "דכוותך", "עייל", "שלמים", "לא", "תעייל"]
def paragraph8 : List String := ["ומאחר", "דנפקא", "לן", "מאתך", "לחיות", "זרע", "למה", "לי", "מהו", "דתימא", "אתך", "לצותא", "בעלמא", "אפי'", "זקן", "אפילו", "סריס", "קמשמע", "לן:"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev admit134 (likeNoah fertile : Bool) := likeNoah && fertile

def inPassage (p : Person) : Bool :=
  if p = «noah» then decide ((words.drop 18).take 1 = ["נח"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «noah» = true ∧
     (words.drop 7).take 5 = ["טריפה", "יולדת", "מאי", "איכא", "למימר"] ∧
     (words.drop 14).take 3 = ["אתך", "בדומין", "לך"] ∧
     (words.drop 47).take 5 = ["דכוותך", "עייל", "שלמים", "לא", "תעייל"]) ∧
    (admit134 false f = false ∧ admit134 true true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «noah» = true ∧
     (words.drop 56).take 4 = ["לחיות", "זרע", "למה", "לי"] ∧
     (words.drop 62).take 9 = ["אתך", "לצותא", "בעלמא", "אפי'", "זקן", "אפילו", "סריס", "קמשמע", "לן:"]) ∧
    (admit134 true f = f ∧ admit134 true false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.NoahsCompanionsAndPreservingSeed
