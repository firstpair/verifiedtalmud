import VerifiedTalmud.Catalog
/-! 26a:4–6. The flags mark a partition made for privacy and one made for resting. Each objection to Rava removes one kind. Combine Rav Assi’s rule with Rav Huna’s rule. The practice of Rabba bar Avuh in Meḥoza is quoted as the background of the second. -/
namespace Talmud.PrivacyAndRestPartitions
open Catalog

def paragraph4 : List String := ["א\"ל", "רב", "פפא", "לרבא", "והאמר", "רב", "אסי", "מחיצות", "אדרכלין", "לא", "שמה", "מחיצה", "אלמא", "כיון", "דלצניעותא", "עבידא", "לה", "לא", "הויא", "מחיצה", "ה\"נ", "כיון", "דלצניעותא", "עבידא", "לא", "הויא", "מחיצה"]
def paragraph5 : List String := ["ואמר", "רב", "הונא", "בריה", "דרב", "יהושע", "לרבא", "והאמר", "רב", "הונא", "מחיצה", "העשויה", "לנחת", "לא", "שמה", "מחיצה"]
def paragraph6 : List String := ["דהא", "רבה", "בר", "אבוה", "מערב", "לה", "לכולה", "מחוזא", "ערסייתא", "ערסייתא", "משום", "פירא", "דבי", "תורי", "והא", "פירא", "דבי", "תורי", "כמחיצה", "העשויה", "לנחת", "דמיא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev counts (privacy rest : Bool) := !privacy && !rest

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 1 = ["פפא"]) else
  if p = «rava» then decide ((words.drop 3).take 1 = ["לרבא"]) else
  if p = «rav-assi» then decide ((words.drop 6).take 1 = ["אסי"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 27).take 6 = ["ואמר", "רב", "הונא", "בריה", "דרב", "יהושע"]) else
  if p = «rav-huna» then decide ((words.drop 34).take 4 = ["והאמר", "רב", "הונא", "מחיצה"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 44).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-assi» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 7).take 5 = ["מחיצות", "אדרכלין", "לא", "שמה", "מחיצה"] ∧
     (words.drop 13).take 7 = ["כיון", "דלצניעותא", "עבידא", "לה", "לא", "הויא", "מחיצה"]) ∧
    (counts true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (p r : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-assi» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 37).take 6 = ["מחיצה", "העשויה", "לנחת", "לא", "שמה", "מחיצה"] ∧
     (words.drop 47).take 6 = ["מערב", "לה", "לכולה", "מחוזא", "ערסייתא", "ערסייתא"]) ∧
    (counts p r = true ↔ p = false ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases r <;> decide

end Talmud.PrivacyAndRestPartitions
