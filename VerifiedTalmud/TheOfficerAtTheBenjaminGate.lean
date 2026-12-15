import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 42a:1. Read the two son-of clauses consecutively. The preceding discussion on Sotah 41b identifies the grandfather through Jeremiah’s exchange with Hananiah. The officer is the grandson in the preceding argument. Jeremiah is the prophet who denies the charge. -/
namespace Talmud.TheOfficerAtTheBenjaminGate
open Catalog

def words : List String := ["(ירמיהו", "לז,", "יג)", "ויהי", "הוא", "בשער", "בנימן", "ושם", "בעל", "פקידות", "ושמו", "יראיה", "בן", "שלמיה", "בן", "חנניה", "ויתפש", "את", "ירמיהו", "הנביא", "לאמר", "אל", "הכשדים", "אתה", "נופל", "ויאמר", "(לו)", "ירמיה", "שקר", "אינני", "נופל", "אל", "הכשדים", "וגו'", "וכתי'", "ויתפש", "ירמיהו", "ויביאהו", "אל", "השרים"]

abbrev fatherOf (p : Person) := if p = «irijah-son-of-shelemiah» then some «shelemiah-son-of-hananiah» else if p = «shelemiah-son-of-hananiah» then some «hanania-b-azzur» else none
abbrev encounter := («irijah-son-of-shelemiah»,«jeremiah»)

def inPassage (p : Person) : Bool :=
  if p = «irijah-son-of-shelemiah» then decide ((words.drop 11).take 1 = ["יראיה"]) else
  if p = «shelemiah-son-of-hananiah» then decide ((words.drop 13).take 1 = ["שלמיה"]) else
  if p = «hanania-b-azzur» then decide ((words.drop 15).take 1 = ["חנניה"]) else
  if p = «jeremiah» then decide ((words.drop 18).take 1 = ["ירמיהו"]) else
  false

theorem textualCase  :
    (inPassage «irijah-son-of-shelemiah» = true ∧
     inPassage «shelemiah-son-of-hananiah» = true ∧
     inPassage «hanania-b-azzur» = true ∧
     inPassage «jeremiah» = true ∧
     (words.drop 10).take 6 = ["ושמו", "יראיה", "בן", "שלמיה", "בן", "חנניה"]) ∧
    ((fatherOf «irijah-son-of-shelemiah»).bind fatherOf = some «hanania-b-azzur» ∧ fatherOf «irijah-son-of-shelemiah» ≠ some «hanania-b-azzur») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «irijah-son-of-shelemiah» = true ∧
     inPassage «shelemiah-son-of-hananiah» = true ∧
     inPassage «hanania-b-azzur» = true ∧
     inPassage «jeremiah» = true ∧
     (words.drop 16).take 4 = ["ויתפש", "את", "ירמיהו", "הנביא"] ∧
     (words.drop 25).take 4 = ["ויאמר", "(לו)", "ירמיה", "שקר"] ∧
     (words.drop 35).take 5 = ["ויתפש", "ירמיהו", "ויביאהו", "אל", "השרים"]) ∧
    (encounter.2 = «jeremiah» ∧ encounter.1 ≠ encounter.2 ∧ (fatherOf encounter.1).bind fatherOf = some «hanania-b-azzur») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheOfficerAtTheBenjaminGate
