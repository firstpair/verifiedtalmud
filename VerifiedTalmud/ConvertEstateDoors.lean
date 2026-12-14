import VerifiedTalmud.Catalog
/-! 53b:6–8. The flags record building the structure and setting up its doors. The builder merely turned over bricks. Measure in whole cubits. Rav Ḥisda adds that it be opposite the entrance, and Rav Amram reports a further mode of acquisition from Rav Sheshet. Neither is modeled. -/
namespace Talmud.ConvertEstateDoors
open Catalog

def paragraph6 : List String := ["א\"ר", "נחמן", "אמר", "רבה", "בר", "אבוה", "הבונה", "פלטרין", "גדולים", "בנכסי", "הגר", "ובא", "אחר", "והעמיד", "להן", "דלתות", "קנה", "מאי", "טעמא", "קמא", "לבני", "בעלמא", "הוא", "דאפיך"]
def paragraph7 : List String := ["אמר", "רב", "דימי", "בר", "יוסף", "א\"ר", "אלעזר", "המוצא", "פלטרין", "בנכסי", "הגר", "וסד", "בהן", "סיוד", "אחד", "או", "כיור", "אחד", "קנאן", "וכמה", "אמר", "רב", "יוסף", "אמה", "אמר", "רב", "חסדא", "וכנגד", "הפתח"]
def paragraph8 : List String := ["אמר", "רב", "עמרם", "האי", "מילתא", "אמר", "לן", "רב", "ששת", "ואנהרינהו", "עינין", "ממתניתא", "המציע", "מצעות", "בנכסי", "הגר", "קנה", "ואנהרינהו", "עינין", "ממתניתא", "מאי", "היא", "דתניא", "כיצד", "בחזקה", "נעל", "לו", "מנעלו", "או", "התיר", "לו", "מנעלו", "או", "שהוליך", "כליו", "אחריו", "לבית", "המרחץ", "והפשיטו", "והרחיצו", "סכו", "גרדו", "והלבישו", "והנעילו", "והגביהו", "קנאו", "אמר", "ר\"ש", "לא", "תהא", "חזקה", "גדולה", "מהגבהה", "שהגבהה", "קונה", "בכל", "מקום"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev acquires (_built doors : Bool) := doors
def enough (cubits : Nat) := 1 ≤ cubits

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 1 = ["נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 3).take 3 = ["רבה", "בר", "אבוה"]) else
  if p = «rav-dimi-b-yosef» then decide ((words.drop 26).take 3 = ["דימי", "בר", "יוסף"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 45).take 3 = ["רב", "יוסף", "אמה"]) else
  if p = «rav-chisda» then decide ((words.drop 50).take 1 = ["חסדא"]) else
  if p = «rav-amram» then decide ((words.drop 55).take 1 = ["עמרם"]) else
  if p = «rav-sheshet» then decide ((words.drop 61).take 1 = ["ששת"]) else
  false

theorem textualCase (b d : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav-dimi-b-yosef» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-amram» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 6).take 11 = ["הבונה", "פלטרין", "גדולים", "בנכסי", "הגר", "ובא", "אחר", "והעמיד", "להן", "דלתות", "קנה"]) ∧
    (acquires b d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

theorem consequence (c : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav-dimi-b-yosef» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-amram» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 35).take 8 = ["וסד", "בהן", "סיוד", "אחד", "או", "כיור", "אחד", "קנאן"] ∧
     (words.drop 43).take 5 = ["וכמה", "אמר", "רב", "יוסף", "אמה"] ∧
     (words.drop 65).take 5 = ["המציע", "מצעות", "בנכסי", "הגר", "קנה"]) ∧
    (enough c ↔ 0 < c) := by
  refine ⟨by decide, ?_⟩
  unfold enough
  omega

end Talmud.ConvertEstateDoors
