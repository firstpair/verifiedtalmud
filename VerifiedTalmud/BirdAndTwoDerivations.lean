import VerifiedTalmud.Catalog
/-! 5:4:5. Hold the leaven condition fixed. In the cases modeled the broad blood reading extends past the narrower slaughter category. Classify a single proposed precedent as either a penalty or an exemption. An unrestricted analogy licenses more cases precisely for an exempt precedent. -/
namespace Talmud.BirdAndTwoDerivations
open Catalog

def words : List String := ["מָלַק", "עוֹף", "עַל", "חָמֵץ.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "חַיָיב.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "פָּטוּר.", "מָאן", "דְּאָמַר.", "חַיָיב.", "דַּם", "מִכָּל", "מָקוֹם.", "וּמָאן", "דְּאָמַר.", "פָּטוּר.", "זֶבַח.", "יָצָא", "עוֹף", "שֶׁאֵינוֹ", "זֶבַח.", "רִבִּי", "יַעֲקֹב", "בַּר", "זַבְדִּי", "בְּעָא", "קוֹמֵי", "רִבִּי", "יוֹסֵה.", "מָאן", "דְּאָמַר.", "חַיָיב.", "נִיחָא.", "כְּמַה", "דְתֵימַר", "לְעִנְיַין", "פְּטוֹר.", "מָאן", "דְּאָמַר.", "פָּטוּר.", "מַה", "טַעֲמָא.", "אָמַר", "לֵיהּ.", "לְמֵידִין", "עוֹנֶשׁ", "מֵעוֹנֶשׁ", "וְאֵין", "לְמֵידִין", "עוֹנֶשׁ", "מִפְּטוֹר."]

def covers (inclusive blood sacrifice : Bool) := blood && (inclusive || sacrifice)
def precedent (penalty exemption : Bool) := penalty && !exemption

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-zavdi» then decide ((words.drop 26).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "זַבְדִּי"]) else
  false

theorem textualCase (b s : Bool) :
    (inPassage «rabbi-yaakov-b-zavdi» = true ∧
     (words.drop 15).take 3 = ["דַּם", "מִכָּל", "מָקוֹם."] ∧
     (words.drop 22).take 4 = ["יָצָא", "עוֹף", "שֶׁאֵינוֹ", "זֶבַח."]) ∧
    (covers true b s ≠ covers false b s ↔ b = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

theorem consequence (p e : Bool) :
    (inPassage «rabbi-yaakov-b-zavdi» = true ∧
     (words.drop 49).take 7 = ["לְמֵידִין", "עוֹנֶשׁ", "מֵעוֹנֶשׁ", "וְאֵין", "לְמֵידִין", "עוֹנֶשׁ", "מִפְּטוֹר."]) ∧
    ((p || e) ≠ precedent p e ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases e <;> decide

end Talmud.BirdAndTwoDerivations
