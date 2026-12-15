import VerifiedTalmud.Catalog
/-! 56b:15. Each location has its own singular marker. The second has a prefixed conjunction. The third marker belongs to the hut in the same-day tradition. -/
namespace Talmud.TwoCalvesAndOneHut
open Catalog

def words : List String := ["במתניתא", "תנא", "אותו", "היום", "שהכניס", "ירבעם", "שני", "עגלי", "זהב", "אחד", "בבית", "אל", "ואחד", "בדן", "נבנה", "צריף", "אחד", "וזהו", "איטליאה", "של", "יון:"]

abbrev one65 := words.count "אחד"

def inPassage (p : Person) : Bool :=
  if p = «yerovam-(son-of-nebat)» then decide ((words.drop 5).take 1 = ["ירבעם"]) else
  false

theorem textualCase  :
    (inPassage «yerovam-(son-of-nebat)» = true ∧
     (words.drop 6).take 8 = ["שני", "עגלי", "זהב", "אחד", "בבית", "אל", "ואחד", "בדן"]) ∧
    (words.idxOf "בבית" < words.idxOf "ואחד" ∧ words.idxOf "ואחד" + 1 = words.idxOf "בדן" ∧ words.idxOf "בדן" < words.length) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «yerovam-(son-of-nebat)» = true ∧
     (words.drop 2).take 2 = ["אותו", "היום"] ∧
     (words.drop 14).take 7 = ["נבנה", "צריף", "אחד", "וזהו", "איטליאה", "של", "יון:"]) ∧
    (one65 + words.count "ואחד" = 3 ∧ words.idxOf "בדן" < words.idxOf "צריף" ∧ words.idxOf "צריף" < words.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoCalvesAndOneHut
