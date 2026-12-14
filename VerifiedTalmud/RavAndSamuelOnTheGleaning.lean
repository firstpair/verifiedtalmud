import VerifiedTalmud.Catalog
/-! 3:3:2. Rav explains it as pvrgrh, not as sproutings; the flag marks the reading “sproutings”. Samuel explains it as sproutings. -/
namespace Talmud.RavAndSamuelOnTheGleaning
open Catalog

def words : List String := ["הלכה:", "רַב", "אָמַר", "פורגרה", "וּשְׁמוּאֵל", "אָמַר", "צוּמְחָתָה."]

abbrev meaning (sage : Person) (sprouts : Bool) : Bool := if sage = «shmuel-(amora)» then sprouts else !sprouts

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 1 = ["רַב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["וּשְׁמוּאֵל"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 1).take 3 = ["רַב", "אָמַר", "פורגרה"]) ∧
    (meaning «rav» false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 3 = ["וּשְׁמוּאֵל", "אָמַר", "צוּמְחָתָה."]) ∧
    (meaning «shmuel-(amora)» true = true ∧ meaning «shmuel-(amora)» false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavAndSamuelOnTheGleaning
