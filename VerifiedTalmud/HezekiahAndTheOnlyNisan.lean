import VerifiedTalmud.Catalog
/-! 10b:9. Months are counted from Nisan as 0. The verse teaches: this is Nisan, and there is no other Nisan, so among the twelve months only one is Nisan. The function gives the king who intercalated Nisan: Hezekiah, whose act seems to contradict the verse. -/
namespace Talmud.HezekiahAndTheOnlyNisan
open Catalog

def words : List String := ["ומי", "לית", "ליה", "לחזקיהו", "(שמות", "יב,", "ב)", "החדש", "הזה", "לכם", "ראש", "חדשים", "זה", "ניסן", "ואין", "אחר", "ניסן"]

abbrev countNisan (months : List Nat) : Nat := (months.filter (· == 0)).length
abbrev intercalator (addedNisan : Bool) : Option Person := if addedNisan then some «hezekiah» else none

def inPassage (p : Person) : Bool :=
  if p = «hezekiah» then decide ((words.drop 3).take 1 = ["לחזקיהו"]) else
  false

theorem textualCase  :
    (inPassage «hezekiah» = true ∧
     (words.drop 12).take 5 = ["זה", "ניסן", "ואין", "אחר", "ניסן"]) ∧
    (countNisan (List.range 12) = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «hezekiah» = true ∧
     (words.drop 0).take 4 = ["ומי", "לית", "ליה", "לחזקיהו"]) ∧
    (intercalator true = some «hezekiah» ∧ intercalator false = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HezekiahAndTheOnlyNisan
