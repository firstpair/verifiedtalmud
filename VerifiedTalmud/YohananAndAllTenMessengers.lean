import VerifiedTalmud.Catalog
/-! 6:7:4. Count those still available to carry out the mandate. Between one and nine inclusive, the ordinary instruction can be fulfilled while the instruction to all ten cannot. Both retain a single final handover. Under the reported comparison to an instruction to all, one further loss changes a valid mandate to an invalid one only when all ten were still available. In the ordinary case that transition occurs at one. -/
namespace Talmud.YohananAndAllTenMessengers
open Catalog

def words : List String := ["אָמַר", "לַעֲשָׂרָה.", "הוֹלִיכוּ", "אֶת", "הַגֵּט", "הַזֶּה.", "אֶחָד", "מוֹלִיךְ", "עַל", "יְדֵי", "כוּלָּן.", "כּוּלְּכֶם", "הוֹלִיכוּ.", "כּוּלָּם", "מוֹלִיכִין", "וְאֶחָד", "נוֹתֵן", "עַל", "יְדֵי", "כוּלָּן.", "לְפִיכָךְ", "אִם", "מֵת", "אֶחָד", "מֵהֶן", "הֲרֵי", "הַגֵּט", "בָּטֶל.", "רִבִּי", "יוֹחָנָן", "בְּשֵׁם", "רִבִּי", "אֶלְעָזָר", "דְּמִן", "רוֹמָא.", "הַמְזַכֶּה", "כְּאוֹמֵר.", "כּוּלְּכֶם."]

def sufficient (allAsked : Bool) (present : Nat) := (if allAsked then 10 else 1) ≤ present

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 28).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 5 = ["אֶחָד", "מוֹלִיךְ", "עַל", "יְדֵי", "כוּלָּן."] ∧
     (words.drop 11).take 2 = ["כּוּלְּכֶם", "הוֹלִיכוּ."] ∧
     (words.drop 13).take 7 = ["כּוּלָּם", "מוֹלִיכִין", "וְאֶחָד", "נוֹתֵן", "עַל", "יְדֵי", "כוּלָּן."]) ∧
    ((sufficient false n ∧ ¬ sufficient true n) ↔ 1 ≤ n ∧ n ≤ 9) := by
  refine ⟨by decide, ?_⟩
  simp [sufficient] <;> omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 7 = ["אִם", "מֵת", "אֶחָד", "מֵהֶן", "הֲרֵי", "הַגֵּט", "בָּטֶל."] ∧
     (words.drop 35).take 3 = ["הַמְזַכֶּה", "כְּאוֹמֵר.", "כּוּלְּכֶם."]) ∧
    ((sufficient true n ∧ ¬ sufficient true (n-1) ↔ n = 10) ∧ (sufficient false n ∧ ¬ sufficient false (n-1) ↔ n = 1)) := by
  refine ⟨by decide, ?_⟩
  simp [sufficient] <;> omega

end Talmud.YohananAndAllTenMessengers
