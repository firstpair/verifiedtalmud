import VerifiedTalmud.Catalog
/-! 4:2:6. The first flag says the olives were salted; the second that they were taken together. If either alone made them ṭevel, the other would be superfluous. Both together make the produce ṭevel. -/
namespace Talmud.SaltingAndTakingTogether
open Catalog

def words : List String := ["לֵית", "הָדָא", "פְלִיגָא", "עַל", "רַב.", "דְּרַב", "אָמַר", "הוּא", "אָסוּר", "לוֹכַל.", "פָּתַר", "לָהּ", "בְּעוֹשֶׂה", "מַעֲטָן", "בַּשָּׂדֶה", "וְקַשְׁיָא", "אִם", "מֶלַח", "טוֹבֶלֶת", "לָמָּה", "לִי", "צֵירוּף", "אִם", "צֵירוּף", "לָמָּה", "לִי", "מֶלַח.", "אֶלָּא", "עַל", "יְדֵי", "זֶה", "וְעַל", "יְדֵי", "זֶה."]

abbrev makesTevel (salting takenTogether : Bool) := salting && takenTogether

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 4 = ["דְּרַב", "אָמַר", "הוּא", "אָסוּר"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 16).take 6 = ["אִם", "מֶלַח", "טוֹבֶלֶת", "לָמָּה", "לִי", "צֵירוּף"]) ∧
    (makesTevel true false = false ∧ makesTevel false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (s t : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 27).take 7 = ["אֶלָּא", "עַל", "יְדֵי", "זֶה", "וְעַל", "יְדֵי", "זֶה."]) ∧
    (makesTevel s t = true ↔ s = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

end Talmud.SaltingAndTakingTogether
