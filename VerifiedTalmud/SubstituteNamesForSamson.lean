import VerifiedTalmud.Catalog
/-! 1:2:6. The flags record the proper term and a substitute term; either binds. Count the three forms once each. -/
namespace Talmud.SubstituteNamesForSamson
open Catalog

def words : List String := ["כְּשֵׁם", "שֶׁכִּינּוּי", "נְזִירוּת", "כַּנְּזִירוּת", "כָּךְ", "כִּינּוּי", "שִׁמְשׁוֹן", "כְּשִׁמְשׁוֹן.", "הֵיי", "דֵין", "אִינּוּן", "כִּינּוּיֵי", "שִׁמְשׁוֹן.", "אָמַר", "רִבִּי", "אֲבִינָא.", "שִׁמְשׁוֹךְ", "שִׁמְשׁוֹר", "שִׁמְשׁוֹץ."]

abbrev vowBinds (properTerm substituteTerm : Bool) := properTerm || substituteTerm

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avina» then decide ((words.drop 13).take 3 = ["אָמַר", "רִבִּי", "אֲבִינָא."]) else
  if p = «samson» then decide ((words.drop 5).take 2 = ["כִּינּוּי", "שִׁמְשׁוֹן"]) else
  false

theorem textualCase (p s : Bool) :
    (inPassage «rabbi-avina» = true ∧
     inPassage «samson» = true ∧
     (words.drop 0).take 7 = ["כְּשֵׁם", "שֶׁכִּינּוּי", "נְזִירוּת", "כַּנְּזִירוּת", "כָּךְ", "כִּינּוּי", "שִׁמְשׁוֹן"]) ∧
    (vowBinds p s = false ↔ p = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

theorem consequence (formOne formTwo formThree : Nat) :
    (inPassage «rabbi-avina» = true ∧
     inPassage «samson» = true ∧
     (words.drop 16).take 3 = ["שִׁמְשׁוֹךְ", "שִׁמְשׁוֹר", "שִׁמְשׁוֹץ."]) ∧
    (formOne = 1 → formTwo = 1 → formThree = 1 → formOne + formTwo + formThree = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SubstituteNamesForSamson
