import VerifiedTalmud.Catalog
/-! 5:2:3. View 1 is Rebbi Berekhiah’s, 2 Rebbi Mana’s; the flag marks heave given against the baraita’s instruction. Rebbi Berekhiah holds it effective. For Rebbi Mana it is not effective, since that heave itself makes the produce ṭevel for tithe; heave given properly is effective on either view. -/
namespace Talmud.EmpoweredHeaveAgainstTheRule
open Catalog

def words : List String := ["תַּנֵּי", "לֹא", "יִתְרוֹם.", "עָבַר", "וְתָרַם", "רִבִּי", "בְּרֶכְיָה", "אָמַר", "יָפֶה", "כּוֹחוֹ.", "רִבִּי", "מָנָא", "אָמַר", "לֹא", "יָפֶה", "כּוֹחוֹ.", "אוֹתָהּ", "הַתְּרוּמָה", "שֶׁהוּא", "מַפְרִישׁ", "טוֹבְלָהּ", "לְמַעֲשֵׂר."]

abbrev heaveEffective (view : Nat) (gaveAgainstRule : Bool) : Bool := !gaveAgainstRule || view == 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-berekhyah» then decide ((words.drop 5).take 3 = ["רִבִּי", "בְּרֶכְיָה", "אָמַר"]) else
  if p = «rabbi-mana-(ii)» then decide ((words.drop 10).take 3 = ["רִבִּי", "מָנָא", "אָמַר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-berekhyah» = true ∧
     inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 5).take 5 = ["רִבִּי", "בְּרֶכְיָה", "אָמַר", "יָפֶה", "כּוֹחוֹ."]) ∧
    (heaveEffective 1 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-berekhyah» = true ∧
     inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 10).take 6 = ["רִבִּי", "מָנָא", "אָמַר", "לֹא", "יָפֶה", "כּוֹחוֹ."]) ∧
    (heaveEffective 2 true = false ∧ heaveEffective 2 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EmpoweredHeaveAgainstTheRule
