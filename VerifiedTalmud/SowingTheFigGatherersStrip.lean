import VerifiedTalmud.Catalog
/-! 82b:9–12. Abaye asks Rav Yosef, who points to the outer garden’s owner sowing the path. The first flag marks a loss to the tree buyer, the second a side path. The buyer’s fruit would be soiled, so as with a side path neither party may sow. -/
namespace Talmud.SowingTheFigGatherersStrip
open Catalog

def paragraph9 : List String := ["א\"ל", "אביי", "לרב", "יוסף", "אותן", "אורה", "וסלו", "מי", "זורען", "א\"ל", "תניתוה", "החיצון", "זורע", "את", "הדרך"]
def paragraph10 : List String := ["א\"ל", "מי", "דמי", "התם", "לית", "ליה", "פסידא", "ללוקח", "אבל", "הכא", "אית", "ליה", "פסידא", "ללוקח", "דא\"ל", "קמיטנפי", "פירי"]
def paragraph11 : List String := ["הא", "לא", "דמיא", "אלא", "לסיפא", "וזה", "וזה", "אינן", "רשאין", "לזורעה"]
def paragraph12 : List String := ["תניא", "כוותיה", "דאביי", "הרי", "זה", "קנה", "תחתיהן", "וביניהן", "וחוצה", "להן", "כמלוא", "אורה", "וסלו", "וזה", "וזה", "אינן", "רשאין", "לזורעה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev maySow (buyerLoses sidePath : Bool) := !buyerLoses && !sidePath

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 2 = ["לרב", "יוסף"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 4).take 5 = ["אותן", "אורה", "וסלו", "מי", "זורען"]) ∧
    (maySow false false = true ∧ maySow true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (l : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 37).take 5 = ["וזה", "וזה", "אינן", "רשאין", "לזורעה"]) ∧
    (maySow l true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.SowingTheFigGatherersStrip
