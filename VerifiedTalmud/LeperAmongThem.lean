import VerifiedTalmud.Catalog
/-! 114b:9. The flag says whether the person is a leper. The leper, who does. -/
namespace Talmud.LeperAmongThem
open Catalog

def words : List String := ["מחוסר", "זמן", "כו':", "והני", "בני", "אשמות", "נינהו", "אמר", "זעירי", "תני", "מצורע", "בהדייהו:"]

abbrev bringsGuilt2341 (leper : Bool) := leper

def inPassage (p : Person) : Bool :=
  if p = «zeiri» then decide ((words.drop 7).take 2 = ["אמר", "זעירי"]) else
  false

theorem textualCase  :
    (inPassage «zeiri» = true ∧
     (words.drop 3).take 4 = ["והני", "בני", "אשמות", "נינהו"]) ∧
    (bringsGuilt2341 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «zeiri» = true ∧
     (words.drop 9).take 3 = ["תני", "מצורע", "בהדייהו:"]) ∧
    (bringsGuilt2341 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeperAmongThem
