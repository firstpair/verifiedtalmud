import VerifiedTalmud.Catalog
/-! 111b:10. Read Rabbi Oshaya’s extant-object clause in Rami bar Ḥama’s reply, completed at 112a. Transfer alone does not complete acquisition before despair. Leave land-backed debt aside. Rav Ḥisda’s preceding reply uses after despair for a missing object. Rami bar Ḥama uses before despair for the extant one. The transfer test distinguishes those times only if there was transfer. -/
namespace Talmud.TheExtantObjectBeforeDespair
open Catalog

def words : List String := ["אמר", "מר", "גזילה", "קיימת", "חייבין", "לשלם", "נימא", "תיהוי", "תיובתא", "דרמי", "בר", "חמא", "אמר", "לך", "רמי", "בר", "חמא", "כי", "תניא", "ההיא"]

def context111bp10 : List String := ["אמר", "מר", "גזילה", "קיימת", "חייבין", "לשלם", "נימא", "תיהוי", "תיובתא", "דרמי", "בר", "חמא", "אמר", "לך", "רמי", "בר", "חמא", "כי", "תניא", "ההיא"]
def context111bp8 : List String := ["אלא", "אמר", "רבא", "כי", "שכיבנא", "ר'", "אושעיא", "נפיק", "לוותי", "דתריצנא", "מתני'", "כוותיה", "דתני", "רבי", "אושעיא", "הגוזל", "ומאכיל", "את", "בניו", "פטורין", "מלשלם", "הניח", "לפניהם", "גזילה", "קיימת", "חייבין", "אין", "הגזילה", "קיימת", "פטורין", "הניח", "להם", "אביהם", "אחריות", "נכסים", "חייבין", "לשלם"]
def context111bp9 : List String := ["אמר", "מר", "אין", "הגזילה", "קיימת", "פטורין", "נימא", "תיהוי", "תיובתא", "דרב", "חסדא", "אמר", "לך", "רב", "חסדא", "כי", "תניא", "ההיא", "לאחר", "יאוש"]
def context112ap1 : List String := ["לפני", "יאוש"]
def acquired (transfer despair : Bool) := transfer && despair
def restore (extant transfer despair : Bool) := extant && !acquired transfer despair
def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((context111bp10.drop 14).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rabbi-oshaya» then decide ((context111bp8.drop 13).take 2 = ["רבי", "אושעיא"]) else
  if p = «rav-chisda» then decide ((context111bp9.drop 13).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (transfer : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 2).take 4 = ["גזילה", "קיימת", "חייבין", "לשלם"] ∧
     (words.drop 6).take 6 = ["נימא", "תיהוי", "תיובתא", "דרמי", "בר", "חמא"]) ∧
    (((context112ap1.drop 0).take 2 = ["לפני", "יאוש"]) ∧ (restore true transfer false = true ∧ (restore true transfer true = false ↔ transfer = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases transfer <;> decide

theorem consequence (transfer : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 12).take 8 = ["אמר", "לך", "רמי", "בר", "חמא", "כי", "תניא", "ההיא"]) ∧
    (((context112ap1.drop 0).take 2 = ["לפני", "יאוש"] ∧ (context111bp9.drop 18).take 2 = ["לאחר", "יאוש"]) ∧ (acquired transfer false ≠ acquired transfer true ↔ transfer = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases transfer <;> decide

end Talmud.TheExtantObjectBeforeDespair
