import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 17b:5–6. Rav Aḥa son of Rav Avya asks about an edge like the beard of grain. Rav Ashi would gladly eat meat slaughtered with it. The verse says slaughter with this and eat. The first flag marks the inspection he derives from it. -/
namespace Talmud.KnifeInspectionSource
open Catalog

def paragraph5 : List String := ["אמר", "ליה", "רב", "אחא", "בריה", "דרב", "אויא", "לרב", "אשי", "דמיא", "לסאסאה", "מאי", "אמר", "ליה", "מאן", "יהיב", "לן", "מבשריה", "ואכלינן"]
def paragraph6 : List String := ["אמר", "רב", "חסדא", "מנין", "לבדיקת", "סכין", "מן", "התורה", "שנאמר", "(שמואל", "א", "יד,", "לד)", "ושחטתם", "בזה", "ואכלתם"]

def words : List String := paragraph5 ++ paragraph6
abbrev fit (likeAwn snags : Bool) := likeAwn || !snags
abbrev mayEat (inspected slaughtered : Bool) := inspected && slaughtered

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-avya» then decide ((words.drop 3).take 4 = ["אחא", "בריה", "דרב", "אויא"]) else
  if p = «rav-ashi» then decide ((words.drop 7).take 2 = ["לרב", "אשי"]) else
  if p = «rav-chisda» then decide ((words.drop 19).take 3 = ["אמר", "רב", "חסדא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-aha-b-rav-avya» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 14).take 5 = ["מאן", "יהיב", "לן", "מבשריה", "ואכלינן"]) ∧
    (fit true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav-aha-b-rav-avya» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 22).take 5 = ["מנין", "לבדיקת", "סכין", "מן", "התורה"]) ∧
    (mayEat i true = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.KnifeInspectionSource
