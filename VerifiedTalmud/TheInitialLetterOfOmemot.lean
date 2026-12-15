import VerifiedTalmud.Catalog
/-! 75b:9. Compare the initial letters of the forms in the Hebrew question. The remaining letters coincide. Yitzḥak points to the form in Ezekiel. Its initial agrees with the second candidate alone. -/
namespace Talmud.TheInitialLetterOfOmemot
open Catalog

def words : List String := ["איבעיא", "להו", "אוממות", "או", "עוממות", "אמר", "רבי", "יצחק", "(יחזקאל", "לא,", "ח)", "ארזים", "לא", "עממוהו", "בגן", "אלהים:"]

abbrev initialAt (n : Nat) := (words[n]?).bind (fun s => s.toList.head?)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 6).take 2 = ["רבי", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 2).take 3 = ["אוממות", "או", "עוממות"]) ∧
    (initialAt 2 = some 'א' ∧ initialAt 4 = some 'ע' ∧ words[2]?.map (fun s => s.toList.tail) = words[4]?.map (fun s => s.toList.tail)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 5).take 3 = ["אמר", "רבי", "יצחק"] ∧
     (words.drop 11).take 5 = ["ארזים", "לא", "עממוהו", "בגן", "אלהים:"]) ∧
    (initialAt 13 = initialAt 4 ∧ initialAt 13 ≠ initialAt 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheInitialLetterOfOmemot
