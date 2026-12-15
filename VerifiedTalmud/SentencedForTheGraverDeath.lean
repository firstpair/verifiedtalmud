import VerifiedTalmud.Catalog
/-! 81a:2–4. Penalties are ranked by severity. The first tanna sentences him to the graver; Rabbi Yosei (the Tanna) to the one he incurred first, whatever its severity. He was already sentenced for the lighter transgression and then committed the graver one. He is not treated as a dead man: he is executed by the graver penalty. -/
namespace Talmud.SentencedForTheGraverDeath
open Catalog

def paragraph2 : List String := ["מתני׳", "מי", "שנתחייב", "בשתי", "מיתות", "בית", "דין", "נידון", "בחמורה", "עבר", "עבירה", "שנתחייב", "שתי", "מיתות", "נידון", "בחמורה", "ר'", "יוסי", "אומר", "נידון", "בזיקה", "הראשונה", "שבאה", "עליו:"]
def paragraph3 : List String := ["גמ׳", "פשיטא", "אלא", "איתגורי", "איתגור"]
def paragraph4 : List String := ["אמר", "רבא", "הכא", "במאי", "עסקינן", "כגון", "שעבר", "עבירה", "קלה", "ונגמר", "דינו", "על", "עבירה", "קלה", "וחזר", "ועבר", "עבירה", "חמורה", "סלקא", "דעתא", "אמינא", "כיון", "דנגמר", "דינו", "לעבירה", "קלה", "האי", "גברא", "קטילא", "הוא", "קמ\"ל"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev sentence (done later : Nat) : Nat := if later > done then later else done
abbrev yoseSentence (first second : Nat) : Nat := first

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 16).take 3 = ["ר'", "יוסי", "אומר"]) else
  if p = «rava» then decide ((words.drop 29).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (a b k : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rava» = true ∧
     (words.drop 14).take 8 = ["נידון", "בחמורה", "ר'", "יוסי", "אומר", "נידון", "בזיקה", "הראשונה"]) ∧
    (sentence a (a + k + 1) = a + k + 1 ∧ yoseSentence a b = a) := by
  refine ⟨by decide, ?_⟩
  unfold sentence yoseSentence
  split <;> omega

theorem consequence (d k : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rava» = true ∧
     (words.drop 34).take 9 = ["כגון", "שעבר", "עבירה", "קלה", "ונגמר", "דינו", "על", "עבירה", "קלה"]) ∧
    (sentence d (d + k + 1) > d) := by
  refine ⟨by decide, ?_⟩
  unfold sentence
  split <;> omega

end Talmud.SentencedForTheGraverDeath
