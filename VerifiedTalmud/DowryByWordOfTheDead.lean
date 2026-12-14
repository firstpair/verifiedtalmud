import VerifiedTalmud.Catalog
/-! 4:14:3. The words of the dead are upheld. The first flag marks his order, the second a binding ketubah condition. No one cancels a ketubah condition by word of mouth. The first flag marks an oral statement, the second a ketubah condition. Which Rebbi Ḥanina, colleague of Rebbi Mana, is meant is unclear, so he is not named. -/
namespace Talmud.DowryByWordOfTheDead
open Catalog

def words : List String := ["חַד", "בַּר", "נַשׁ", "מִי", "דְמַךְ", "אֲמַר.", "יֵיבוֹן", "לְאִיתְּתָא", "דְּהַהוּא", "גַבְרָא", "פֶרְנֵא.", "אֲתָא", "עוֹבְדָא", "קוֹמֵי", "רִבִּי", "מָנָא", "אָמַר.", "יִתְקַיְימוּן", "דִּבְרֵי", "הַמֵּת.", "אָמַר", "לֵיהּ", "רִבִּי", "חֲנִינָה.", "וְיֵשׁ", "אָדָם", "מְבַטֵּל", "תְּנַאי", "כְתוּבָּה", "בַּפֶּה.", "אָמַר", "לֵיהּ.", "אַנְתְּ", "אָמְרָת", "אַתְּ", "מְנָא", "לָךְ.", "אָמַר", "לֵיהּ.", "וְלֹא", "בַגָּלִיל", "אֲנָן", "קַיָימִין.", "וְסַבְרִנָן", "מֵימַר.", "אַנְשֵׁי", "הַגָּלִיל", "חָסוּ", "עַל", "כְּבוֹדָן", "לֹא", "עַל", "מָמוֹנָן."]

abbrev widowGetsDowry (deadSaidSo conditionBinding : Bool) := deadSaidSo || conditionBinding
abbrev oralCancelValid (oral ketubahCondition : Bool) := !(oral && ketubahCondition)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-mana-(ii)» then decide ((words.drop 13).take 3 = ["קוֹמֵי", "רִבִּי", "מָנָא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 17).take 3 = ["יִתְקַיְימוּן", "דִּבְרֵי", "הַמֵּת."]) ∧
    (widowGetsDowry true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 24).take 6 = ["וְיֵשׁ", "אָדָם", "מְבַטֵּל", "תְּנַאי", "כְתוּבָּה", "בַּפֶּה."]) ∧
    (oralCancelValid true k = !k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.DowryByWordOfTheDead
