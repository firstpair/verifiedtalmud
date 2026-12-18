import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 127a:9–12. A true flag selects the report of Rabbah in Rabbi Ḥiyya’s name, which speaks of Rabbi. Rav Yosef’s report speaks of Rabbi Ḥiyya. The Gemara replies that he gave the order and others cleared, each for himself. -/
namespace Talmud.SheavesClearedForStudents
open Catalog

def paragraph9 : List String := ["ת\"ש", "דאמר", "רבה", "אמר", "רבי", "חייא", "פעם", "אחת", "הלך", "רבי", "למקום", "אחד", "וראה", "מקום", "דחוק", "לתלמידים", "ויצא", "לשדה", "ומצא", "שדה", "מלאה", "עומרים", "ועימר", "רבי", "כל", "השדה", "כולה", "(שמע", "מינה", "הכל", "לפי", "האורחין)"]
def paragraph10 : List String := ["ורב", "יוסף", "א\"ר", "הושעיא", "פעם", "אחת", "הלך", "ר'", "חייא", "למקום", "אחד", "וראה", "מקום", "דחוק", "לתלמידים", "ויצא", "לשדה", "ומצא", "שדה", "מלאה", "עומרים", "ועימר", "ר'", "חייא", "כל", "השדה", "כולה", "שמע", "מינה", "הכל", "לפי", "האורחין"]
def paragraph11 : List String := ["ועדיין", "תבעי", "לך", "חד", "גברא", "מפני", "ליה", "לכולא", "או", "דילמא", "כל", "גברא", "וגברא", "מפני", "לנפשיה"]
def paragraph12 : List String := ["ת\"ש", "ועימר", "רבי", "ולטעמיך", "רבי", "בדנפשיה", "עימר", "אלא", "צוה", "ועימר", "ולעולם", "כל", "חד", "וחד", "מפני", "לנפשיה:"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev protagonistRabbi (rabbahVersion : Bool) := rabbahVersion
abbrev clearedAlone (ordered : Bool) := !ordered

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 3 = ["דאמר", "רבה", "אמר"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 5).take 2 = ["חייא", "פעם"]) else
  if p = «rabi» then decide ((words.drop 8).take 3 = ["הלך", "רבי", "למקום"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 32).take 2 = ["ורב", "יוסף"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((paragraph10.drop 2).take 2 = ["א\"ר", "הושעיא"]) else
  false

theorem textualCase (a b : Bool) :
    (participant «rabbi-oshaya» = true) ∧
    ((inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 6).take 6 = ["פעם", "אחת", "הלך", "רבי", "למקום", "אחד"] ∧
     (words.drop 10).take 6 = ["למקום", "אחד", "וראה", "מקום", "דחוק", "לתלמידים"]) ∧
    (protagonistRabbi a ≠ protagonistRabbi b ↔ a ≠ b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (o : Bool) :
    (participant «rabbi-oshaya» = true) ∧
    ((inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 87).take 8 = ["צוה", "ועימר", "ולעולם", "כל", "חד", "וחד", "מפני", "לנפשיה:"]) ∧
    (clearedAlone o = false ↔ o = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.SheavesClearedForStudents
