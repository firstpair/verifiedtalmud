import VerifiedTalmud.Catalog
/-! 8:7:2. The six-word proof text occurs twice with the attribution to Rabbi Levi between its occurrences. The second copy of the proof text ends precisely where the distinct example of Job begins. The wording about offerings follows his name. -/
namespace Talmud.LeviThoughtAndJob
open Catalog

def words : List String := ["הלכה:", "וְהָעוֹלָה", "מְכַפֶּרֶת", "עַל", "הִירְהוּר", "הַלֵּב.", "מַה", "טַעַם.", "וְהָעוֹלָה", "עַל", "רוּחֲכֶם", "הָיֹו", "לֹא", "תִהְיֶה.", "אָמַר", "רִבִּי", "לֵוִי.", "וְהָעוֹלָה", "עַל", "רוּחֲכֶם", "הָיֹו", "לֹא", "תִהְיֶה.", "וְכֵן", "אִיּוֹב", "אוֹמֵר.", "וְהִשְׁכִּים", "בַּבּוֹקֶר", "וְהֶעֱלָה", "עוֹלוֹת", "מִסְפַּר", "כּוּלָּם", "וגו׳.", "[הָדָא", "אוֹמֵר", "שֶׁהָעוֹלָה", "מְכַפֶּרֶת", "עַל", "הִרְהוּר", "הַלֵּב.]"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 8).take 6).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((words.drop 15).take 2 = ["רִבִּי", "לֵוִי."]) else
  if p = «job-of-uz» then decide ((words.drop 24).take 1 = ["אִיּוֹב"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-levi» = true ∧
     inPassage «job-of-uz» = true ∧
     (words.drop 1).take 5 = ["וְהָעוֹלָה", "מְכַפֶּרֶת", "עַל", "הִירְהוּר", "הַלֵּב."] ∧
     (words.drop 14).take 3 = ["אָמַר", "רִבִּי", "לֵוִי."] ∧
     (words.drop 8).take 6 = ["וְהָעוֹלָה", "עַל", "רוּחֲכֶם", "הָיֹו", "לֹא", "תִהְיֶה."]) ∧
    (hits.length = 2 ∧ hits.headD 0 < 14 ∧ 14 < hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-levi» = true ∧
     inPassage «job-of-uz» = true ∧
     (words.drop 23).take 3 = ["וְכֵן", "אִיּוֹב", "אוֹמֵר."] ∧
     (words.drop 28).take 4 = ["וְהֶעֱלָה", "עוֹלוֹת", "מִסְפַּר", "כּוּלָּם"]) ∧
    (hits.getLast?.getD 0 + formula.length = 23 ∧ 24 < (28 : Nat)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeviThoughtAndJob
