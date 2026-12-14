import VerifiedTalmud.Catalog
/-! 95b:9. Method 0 is the ferry, method 1 a scroll opened at random, and any other number a child asked for the verse he learned. Rav, Shmuel and Rabbi Yoḥanan used them in that order. Each sage is given one kind of sign: ferry, scroll and child. -/
namespace Talmud.FerryScrollAndChildOmens
open Catalog

def words : List String := ["רב", "בדיק", "במברא", "ושמואל", "בדיק", "בספרא", "רבי", "יוחנן", "בדיק", "בינוקא"]

def checksBy (method : Nat) : Person := if method = 0 then «rav» else if method = 1 then «shmuel-(amora)» else «rabbi-yochanan-b-napacha»
abbrev omens (ferry scroll child : Nat) : Nat := ferry + scroll + child

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["רב", "בדיק", "במברא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 3 = ["ושמואל", "בדיק", "בספרא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 4 = ["רבי", "יוחנן", "בדיק", "בינוקא"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 6 = ["רב", "בדיק", "במברא", "ושמואל", "בדיק", "בספרא"]) ∧
    (checksBy 0 = «rav» ∧ checksBy 1 = «shmuel-(amora)» ∧ checksBy 2 = «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b c : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 4 = ["רבי", "יוחנן", "בדיק", "בינוקא"]) ∧
    (a = 1 → b = 1 → c = 1 → omens a b c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold omens
  omega

end Talmud.FerryScrollAndChildOmens
