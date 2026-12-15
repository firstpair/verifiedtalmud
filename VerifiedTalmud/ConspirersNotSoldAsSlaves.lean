import VerifiedTalmud.Catalog
/-! 2b:14. Rav Hamnuna (left unnamed, as the catalog does not settle which Rav Hamnuna) first held: where the accused has means of his own he would not be sold, so neither are they. The first flag marks the accused’s means. Then he would have been sold, so they are sold, even if they have means of their own. -/
namespace Talmud.ConspirersNotSoldAsSlaves
open Catalog

def words : List String := ["ואין", "נמכרין", "בעבד", "עברי", "סבר", "רב", "המנונא", "למימר", "ה\"מ", "היכא", "דאית", "ליה", "לדידיה", "דמיגו", "דאיהו", "לא", "נזדבן", "אינהו", "נמי", "לא", "מיזדבנו", "אבל", "היכא", "דלית", "ליה", "לדידיה", "אע\"ג", "דאית", "להו", "לדידהו", "מיזדבנו"]

abbrev accusedSold (hasMeans : Bool) : Bool := !hasMeans
abbrev witnessesSold (accusedMeans witnessMeans : Bool) : Bool := accusedSold accusedMeans && (witnessMeans || !witnessMeans)

theorem textualCase (w : Bool) :
    ((words.drop 0).take 4 = ["ואין", "נמכרין", "בעבד", "עברי"]) ∧
    (witnessesSold true w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    ((words.drop 21).take 5 = ["אבל", "היכא", "דלית", "ליה", "לדידיה"]) ∧
    (witnessesSold false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ConspirersNotSoldAsSlaves
