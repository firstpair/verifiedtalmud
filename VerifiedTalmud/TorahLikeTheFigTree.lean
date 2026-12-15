import VerifiedTalmud.Catalog
/-! 54a:27. Rabbi Ḥiyya bar Abba cites Rabbi Yoḥanan on Proverbs 27:18. The first flag marks one who guards the tree, the second one who keeps coming back to it; given the returning, eating its fruit follows from guarding it. The flags are as before. A fig tree ripens a little at a time, so only one who keeps returning to it finds fruit; one who does not return finds none, as with Torah study. -/
namespace Talmud.TorahLikeTheFigTree
open Catalog

def words : List String := ["א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "מאי", "דכתיב", "(משלי", "כז,", "יח)", "נוצר", "תאנה", "יאכל", "פריה", "למה", "נמשלו", "דברי", "תורה", "כתאנה", "מה", "תאנה", "זו"]

abbrev findsFruit (guards checksOften : Bool) : Bool := guards && checksOften

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 1).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוחנן"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 4 = ["נוצר", "תאנה", "יאכל", "פריה"]) ∧
    (findsFruit g true = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 5 = ["למה", "נמשלו", "דברי", "תורה", "כתאנה"]) ∧
    (findsFruit g false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.TorahLikeTheFigTree
