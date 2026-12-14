import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 73b:9–11. The first flag records that no particular wine was named. Rav Ashi treats the undertaking as an asmakhta, which does not bind. -/
namespace Talmud.NegligentWineAgent
open Catalog

def paragraph9 : List String := ["אמר", "רב", "חמא", "האי", "מאן", "דיהיב", "זוזי", "לחבריה", "למיזבן", "ליה", "חמרא", "ופשע", "ולא", "זבין", "ליה", "משלם", "ליה", "כדקא", "אזיל", "אפרוותא", "דזולשפט"]
def paragraph10 : List String := ["אמר", "אמימר", "אמריתא", "לשמעתא", "קמיה", "דרב", "זביד", "מנהרדעא", "אמר", "כי", "קאמר", "רב", "חמא", "הני", "מילי", "ביין", "סתם", "אבל", "ביין", "זה", "לא", "מי", "יימר", "דמזבני", "ליה", "ניהליה"]
def paragraph11 : List String := ["רב", "אשי", "אמר", "אפי'", "יין", "סתם", "נמי", "לא", "מאי", "טעמא", "אסמכתא", "היא", "ואסמכתא", "לא", "קניא"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev owes (unspecifiedWine ashiView : Bool) := unspecifiedWine && !ashiView

def inPassage (p : Person) : Bool :=
  if p = «rav-hama» then decide ((words.drop 0).take 4 = ["אמר", "רב", "חמא", "האי"]) else
  if p = «amemar» then decide ((words.drop 21).take 2 = ["אמר", "אמימר"]) else
  if p = «rav-zevid-of-nehardea» then decide ((words.drop 25).take 4 = ["קמיה", "דרב", "זביד", "מנהרדעא"]) else
  if p = «rav-ashi» then decide ((words.drop 47).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-hama» = true ∧
     inPassage «amemar» = true ∧
     inPassage «rav-zevid-of-nehardea» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 34).take 8 = ["הני", "מילי", "ביין", "סתם", "אבל", "ביין", "זה", "לא"]) ∧
    (owes u false = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (u : Bool) :
    (inPassage «rav-hama» = true ∧
     inPassage «amemar» = true ∧
     inPassage «rav-zevid-of-nehardea» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 57).take 5 = ["אסמכתא", "היא", "ואסמכתא", "לא", "קניא"]) ∧
    (owes u true = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.NegligentWineAgent
