import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 15b:7. Take the words after “house” as the family designations and the words after “from Ben” as the places of origin. Keep both lists in order. Take the plural testimony collectively. Even two or more high priests can all come from one of the two houses. This tests the weaker reading without assigning a priest to a specific house. -/
namespace Talmud.TwoFamiliesBeforeTheAltar
open Catalog

def words : List String := ["אבל", "אני", "מעיד", "לכם", "על", "שתי", "משפחות", "גדולות", "שהיו", "בירושלים", "משפחת", "בית", "צבועים", "מבן", "עכמאי", "ומשפחת", "בית", "קופאי", "מבן", "מקושש", "שהם", "בני", "צרות", "ומהם", "כהנים", "גדולים", "ושמשו", "על", "גבי", "המזבח"]
def context15bp6 : List String := ["ת\"ש", "שאלו", "את", "ר'", "יהושע", "צרת", "הבת", "מהו", "אמר", "להם", "מחלוקת", "ב\"ש", "וב\"ה", "והלכה", "כדברי", "מי", "אמר", "להם", "מפני", "מה", "אתם", "מכניסין", "ראשי", "בין", "שני", "הרים", "גדולים", "בין", "שתי", "מחלוקות", "גדולות", "בין", "ב\"ש", "ובין", "ב\"ה", "מתיירא", "אני", "שמא", "ירוצו", "גלגלתי"]


def family := [words[12]?, words[17]?]
def places := [words[14]?, words[19]?]
def testimony := (words.drop 24).take 2

def inPassage (p : Person) : Bool :=
  if p = «beit-tzevoim» then decide ((words.drop 11).take 2 = ["בית", "צבועים"]) else
  if p = «beit-kofai» then decide ((words.drop 16).take 2 = ["בית", "קופאי"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context15bp6.drop 1).take 4 = ["שאלו", "את", "ר'", "יהושע"]) else
  false

theorem separateLocations :
    (inPassage «beit-tzevoim» = true ∧
     inPassage «beit-kofai» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 5).take 15 = ["שתי", "משפחות", "גדולות", "שהיו", "בירושלים", "משפחת", "בית", "צבועים", "מבן", "עכמאי", "ומשפחת", "בית", "קופאי", "מבן", "מקושש"]) ∧
    (family = [some "צבועים",some "קופאי"] ∧ places = [some "עכמאי",some "מקושש"] ∧ (family ++ places).Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem testimonyAboutDescendants (n : Nat) :
    (inPassage «beit-tzevoim» = true ∧
     inPassage «beit-kofai» = true ∧
     (words.drop 20).take 10 = ["שהם", "בני", "צרות", "ומהם", "כהנים", "גדולים", "ושמשו", "על", "גבי", "המזבח"]) ∧
    (2 ≤ n → ∃ x y : Nat, x + y = n ∧ (x = 0 ∨ y = 0) ∧ x ≠ y) := by
  refine ⟨by decide, ?_⟩
  intro h
  exact ⟨n,0,by omega⟩

end Talmud.TwoFamiliesBeforeTheAltar
