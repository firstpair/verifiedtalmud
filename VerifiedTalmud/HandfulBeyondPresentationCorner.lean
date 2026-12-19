import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 8b:13–16. All three proposed sources involve blood, whereas the meal offering does not. In one report on 8b:12 Rabbi Yaakov explains the need for the verse to Rabbi Yirmeya bar Taḥlifa. Restrict attention to the courtyard. The southwest corner is required for presentation. Taking a handful is permitted elsewhere too. -/
namespace Talmud.HandfulBeyondPresentationCorner
open Catalog

def paragraph13 : List String := ["מה", "לעולה", "שכן", "כליל", "מחטאת"]
def paragraph14 : List String := ["מה", "לחטאת", "שכן", "מכפרת", "על", "חייבי", "כריתות", "מאשם"]
def paragraph15 : List String := ["מה", "לאשם", "שכן", "מיני", "דמים", "מכולהו", "נמי", "שכן", "מיני", "דמים"]
def paragraph16 : List String := ["אלא", "איצטריך", "ס\"ד", "אמינא", "הואיל", "וכתיב", "(ויקרא", "ב,", "ח)", "והקריבה", "אל", "הכהן", "והגישה", "אל", "המזבח", "וקמץ", "מה", "הגשה", "בקרן", "דרומית", "מערבית", "אף", "קמיצה", "נמי", "בקרן", "דרומית", "מערבית", "קמ\"ל"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
def context8bp12 : List String := ["איכא", "דאמרי", "הוא", "מותיב", "לה", "והוא", "מפרק", "לה", "איכא", "דאמרי", "א\"ל", "ר'", "יעקב", "לר'", "ירמיה", "בר", "תחליפא", "אסברא", "לך", "לא", "נצרכא", "אלא", "להכשיר", "את", "כל", "עזרה", "כולה", "שלא", "תאמר", "הואיל", "ועולה", "קדשי", "קדשים", "ומנחה", "קדשי", "קדשים", "מה", "עולה", "טעונה", "צפון", "אף", "מנחה", "טעונה", "צפון"]
inductive Offering where
  | burnt | sin | guilt | meal
  deriving DecidableEq
def involvesBlood (o : Offering) := decide (o ≠ .meal)
def placeAllowed (presentation southwest : Bool) := !presentation || southwest
def inPassage (p : Person) : Bool :=
  if p = «yaakov-handful-courtyard» then decide ((context8bp12.drop 11).take 2 = ["ר'", "יעקב"]) else
  if p = «rav-yirmeyah-b-tahlifa» then decide ((context8bp12.drop 13).take 4 = ["לר'", "ירמיה", "בר", "תחליפא"]) else
  false

theorem textualCase (x : Offering) :
    (inPassage «yaakov-handful-courtyard» = true ∧
     inPassage «rav-yirmeyah-b-tahlifa» = true ∧
     (words.drop 0).take 4 = ["מה", "לעולה", "שכן", "כליל"] ∧
     (words.drop 5).take 7 = ["מה", "לחטאת", "שכן", "מכפרת", "על", "חייבי", "כריתות"] ∧
     (words.drop 18).take 5 = ["מכולהו", "נמי", "שכן", "מיני", "דמים"]) ∧
    (((context8bp12.drop 22).take 5 = ["להכשיר", "את", "כל", "עזרה", "כולה"]) ∧ (involvesBlood x = true ↔ x = .burnt ∨ x = .sin ∨ x = .guilt)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (sw : Bool) :
    (inPassage «yaakov-handful-courtyard» = true ∧
     inPassage «rav-yirmeyah-b-tahlifa» = true ∧
     (words.drop 35).take 4 = ["והגישה", "אל", "המזבח", "וקמץ"] ∧
     (words.drop 44).take 7 = ["אף", "קמיצה", "נמי", "בקרן", "דרומית", "מערבית", "קמ\"ל"]) ∧
    (((context8bp12.drop 22).take 5 = ["להכשיר", "את", "כל", "עזרה", "כולה"]) ∧ (placeAllowed true sw ≠ placeAllowed false sw ↔ sw = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases sw <;> decide

end Talmud.HandfulBeyondPresentationCorner
