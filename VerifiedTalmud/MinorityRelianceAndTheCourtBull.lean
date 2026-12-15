import VerifiedTalmud.Catalog
/-! 2b:10–15. Order the pair as court and individuals for a minority relying on a ruling. Rav Pappa proposes that neither brings an offering. Model the reply’s order of argument. A separate minority proof would be expected first if that case were not already established. This is a premise about exposition. -/
namespace Talmud.MinorityRelianceAndTheCourtBull
open Catalog

def paragraph10 : List String := ["מאי", "רבנן", "דתניא", "עדיין", "אני", "אומר", "מיעוט", "קהל", "שחטאו", "חייבין", "שאין", "ב\"ד", "מביאין", "על", "ידיהן", "פר", "רוב", "קהל", "שחטאו", "יהו", "פטורין", "שהרי", "בית", "דין", "מביאין", "על", "ידיהם", "פר", "ת\"ל", "מעם", "הארץ", "אפי'", "רובה", "ואפילו", "כולה"]
def paragraph11 : List String := ["במאי", "אילימא", "בשגגת", "מעשה", "[ב\"ד", "שלא", "בהוראה]", "בית", "דין", "מאי", "עבידתייהו", "שלא", "בהוראת", "בית", "דין", "ב\"ד", "מי", "מייתו", "שלא", "בהוראה", "אלא", "בהוראה", "והא", "כי", "כתיב", "מעם", "הארץ", "בשגגת", "מעשה", "הוא", "דכתיב"]
def paragraph12 : List String := ["אלא", "לאו", "הכי", "קאמר", "מיעוט", "קהל", "שחטאו", "בשגגת", "מעשה", "חייבין", "שאין", "ב\"ד", "מביאין", "על", "ידיהן", "פר", "בהוראה", "הא", "הן", "חייבין"]
def paragraph13 : List String := ["יכול", "רוב", "צבור", "שעשו", "בשגגת", "מעשה", "יהו", "פטורין", "שהרי", "ב\"ד", "מביאין", "עליהם", "פר", "[בהוראה]", "ת\"ל", "מעם", "הארץ", "אפילו", "רובו"]
def paragraph14 : List String := ["אמר", "ר\"פ", "ממאי", "דלמא", "לא", "הן", "ולא", "ב\"ד"]
def paragraph15 : List String := ["אי", "הכי", "מאי", "איריא", "דקמהדר", "על", "רובא", "לחיובא", "לאו", "מכלל", "דמיעוט", "בהוראה", "קיימא", "ליה", "דמיחייבו", "בהוראה", "ונהדר", "ברישא", "על", "מיעוט'", "דמיחייב", "בשגגת", "מעשה", "ולבסוף", "ניהדר", "על", "רובא", "לחיובא", "בשגגת", "מעשה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev minorityCase (individual : Bool) := (false,individual)
abbrev needsSeparateProof (minorityKnown : Bool) := !minorityKnown

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 105).take 2 = ["אמר", "ר\"פ"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 6).take 4 = ["מיעוט", "קהל", "שחטאו", "חייבין"] ∧
     (words.drop 82).take 4 = ["בהוראה", "הא", "הן", "חייבין"] ∧
     (words.drop 105).take 8 = ["אמר", "ר\"פ", "ממאי", "דלמא", "לא", "הן", "ולא", "ב\"ד"]) ∧
    ((minorityCase i).1 = false ∧ (minorityCase i).2 = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 115).take 6 = ["מאי", "איריא", "דקמהדר", "על", "רובא", "לחיובא"] ∧
     (words.drop 129).take 7 = ["ונהדר", "ברישא", "על", "מיעוט'", "דמיחייב", "בשגגת", "מעשה"]) ∧
    (needsSeparateProof k = false ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.MinorityRelianceAndTheCourtBull
