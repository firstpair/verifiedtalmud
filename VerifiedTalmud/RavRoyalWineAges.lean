import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 12a:16. Read the ages in completed years. To meet Rav’s description with one vintage, it must exceed the older guest’s age. For a guest of a fixed age, the least additional number of years is the shortfall from the next whole year. -/
namespace Talmud.RavRoyalWineAges
open Catalog

def words : List String := ["(שם,", "ז)", "והשקות", "בכלי", "זהב", "וכלים", "מכלים", "שונים", "משונים", "מיבעי", "ליה", "אמר", "רבא", "יצתה", "בת", "קול", "ואמרה", "להם", "ראשונים", "כלו", "מפני", "כלים", "ואתם", "שונים", "בהם", "ויין", "מלכות", "רב", "אמר", "רב", "מלמד", "שכל", "אחד", "ואחד", "השקהו", "יין", "שגדול", "הימנו", "בשנים"]

def older (wine guest : Nat) : Prop := guest < wine

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 27).take 1 = ["רב"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 11).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (w a b : Nat) :
    (participant «rava» = true) ∧
    ((inPassage «rav» = true ∧
     (words.drop 28).take 11 = ["אמר", "רב", "מלמד", "שכל", "אחד", "ואחד", "השקהו", "יין", "שגדול", "הימנו", "בשנים"]) ∧
    (older w a ∧ older w b ↔ max a b + 1 ≤ w)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold older
  omega

theorem consequence (w n g : Nat) :
    (participant «rava» = true) ∧
    ((inPassage «rav» = true ∧
     (words.drop 35).take 4 = ["יין", "שגדול", "הימנו", "בשנים"]) ∧
    (older (w+n) g ↔ g+1-w ≤ n)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold older
  omega

end Talmud.RavRoyalWineAges
