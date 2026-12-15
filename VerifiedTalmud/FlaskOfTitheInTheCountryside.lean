import VerifiedTalmud.Catalog
/-! 3:6:5. In the Holy Place, once the tithe money is spent, the flask is profane; the first flag marks the Holy Place, the second Rebbi Zeira’s analogy from the verse. Rebbi Zeira reads the Torah as treating spending in the Holy Place and gathering in the countryside alike, so the analogy applies outside the Temple too; without it the countryside flask would remain tithe. The flag marks the countryside case with no analogy. -/
namespace Talmud.FlaskOfTitheInTheCountryside
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "זְעִירָא", "אָמְרָה", "תוֹרָה", "פּוֹרְטֵיהוּ", "בַמִּקְדָּשׁ", "וְכוֹנְסֵהוּ", "בִגְבוּלִין", "מַה", "בְּמִקְדָּשׁ", "יָצָא", "קַנְקַן", "לְחוּלִין.", "אַף", "בִּגְבוּלִין", "נִתְפָּשׂ", "קַנְקַן", "מַעֲשֵׂר."]

abbrev flaskProfane (inTemple analogy : Bool) : Bool := inTemple || analogy
abbrev analogyOf (p : Person) : Bool := decide (p = «rav-zera»)

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 2 = ["רִבִּי", "זְעִירָא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 9).take 5 = ["מַה", "בְּמִקְדָּשׁ", "יָצָא", "קַנְקַן", "לְחוּלִין."]) ∧
    (flaskProfane true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 3).take 6 = ["אָמְרָה", "תוֹרָה", "פּוֹרְטֵיהוּ", "בַמִּקְדָּשׁ", "וְכוֹנְסֵהוּ", "בִגְבוּלִין"]) ∧
    (flaskProfane false (analogyOf «rav-zera») = true ∧ flaskProfane false a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FlaskOfTitheInTheCountryside
