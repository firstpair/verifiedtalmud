import VerifiedTalmud.Catalog
/-! 80a:6. The first flag marks Shmuel’s view (otherwise Rav’s), the second a merging of alleyways (otherwise a joining of Shabbat boundaries). Shmuel requires conferral for alleyways and not for boundaries; Rav holds the reverse. The mishna, as the English explains, requires conferral only for alleyways. The flags are as before. Shmuel’s view follows the mishna in both cases, while Rav’s departs from it, so the Gemara asks for Rav’s reason. -/
namespace Talmud.ShmuelMatchesTheMishnah
open Catalog

def words : List String := ["בשלמא", "לשמואל", "הכא", "תנן", "והכא", "לא", "תנן", "אלא", "לרב", "מאי", "טעמא"]

abbrev needsConferral (shmuel alleyway : Bool) : Bool := if shmuel then alleyway else !alleyway
abbrev matchesMishnah (shmuel alleyway : Bool) : Bool := needsConferral shmuel alleyway == alleyway

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 1 = ["לשמואל"]) else
  if p = «rav» then decide ((words.drop 8).take 1 = ["לרב"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 7 = ["בשלמא", "לשמואל", "הכא", "תנן", "והכא", "לא", "תנן"]) ∧
    (needsConferral true true = true ∧ needsConferral true false = false ∧ needsConferral false a = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 4 = ["אלא", "לרב", "מאי", "טעמא"]) ∧
    (matchesMishnah true a = true ∧ matchesMishnah false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ShmuelMatchesTheMishnah
