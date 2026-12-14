import VerifiedTalmud.Catalog
/-! 5:6:4. The proof is from the blind person. The second flag marks one who remembers the covering. When he remembers the straw. The text compares this to Rabbi Zeira’s explanation about remembering the upper sheaf. -/
namespace Talmud.SheafCoveredWithStraw
open Catalog

def words : List String := ["הָיָה", "כּוּלּוֹ", "מְחוּפֶּה", "בְקַשׁ.", "נִשְׁמְעִינָהּ", "מִן", "הָדָא", "וְכֵן", "הַסּוּמָא", "שֶׁשָּׁכַח", "יֵשׁ", "לוֹ", "שִׁכְחָה.", "וְסוּמָא", "לֹא", "כְּמִי", "שֶׁכּוּלּוֹ", "בְקַשׁ", "מְחוּפֶּה", "הוּא.", "רִבִּי", "יוֹנָה", "אָמַר", "בְּזוֹכֵר", "אֶת", "הַקַּשִּׁים.", "אֲתָא", "דְּרִבִּי", "יוֹנָה", "כְּרִבִּי", "זְעִירָא", "כְּמַה", "דְּרִבִּי", "זְעִירָא", "אָמַר", "בְּזוֹכֵר", "אֶת", "הָעֶלְיוֹן", "כֵּן", "רִבִּי", "יוֹנָה", "אָמַר", "בְּזוֹכֵר", "אֶת", "הַקַּשִּׁים."]

abbrev shikhcha (covered remembersCover : Bool) := !(covered && remembersCover)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 20).take 4 = ["רִבִּי", "יוֹנָה", "אָמַר", "בְּזוֹכֵר"]) else
  if p = «rav-zera» then decide ((words.drop 29).take 2 = ["כְּרִבִּי", "זְעִירָא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 7).take 6 = ["וְכֵן", "הַסּוּמָא", "שֶׁשָּׁכַח", "יֵשׁ", "לוֹ", "שִׁכְחָה."]) ∧
    (shikhcha c false = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 23).take 3 = ["בְּזוֹכֵר", "אֶת", "הַקַּשִּׁים."]) ∧
    (shikhcha true r = false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SheafCoveredWithStraw
