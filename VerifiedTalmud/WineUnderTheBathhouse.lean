import VerifiedTalmud.Catalog
/-! 2:3:4. The first flag marks harm that diminishes the wine, the second that the warmth also improves it. Wine was permitted though it is diminished, because it is improved. The flags are as above. The bathhouse smell spoiled it without improving it, so the mishna’s leniency did not apply. Rav Hoshaia (רב הושעיה) is taken to be rav-hoshaya. -/
namespace Talmud.WineUnderTheBathhouse
open Catalog

def words : List String := ["תַּנֵּי.", "בֶּאֱמֶת", "בְּיַיִן", "הִתִּירוּ", "אַף", "עַל", "פִּי", "שֶׁמְמָעֵטוֹ.", "אֶלָּא", "שֶׁמַּשְׁבִּיחוֹ.", "רַב", "הוֹשַׁעְיָה", "כַּד", "שְׁמַע", "הָדֵין", "תַּנָּיָיה", "יְהַב", "חַמְרֵיהּ", "גַּו", "אִגְרֵיהּ", "דְּבָנִי.", "אַסְרֵיהּ", "חַמְרֵיהּ.", "אָמַר.", "הַמִּשְׁנָה", "הִיטְעָתִי.", "לֹא", "שֶׁהִיטְעָתִי", "הַמִּשְׁנָה", "אֶלָּא", "דְרֵיחָא", "דְבָנִי", "מַסְרִי", "חַמְרֵיהּ."]

abbrev permittedUnder (diminishes improves : Bool) := !diminishes || improves

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((words.drop 10).take 3 = ["רַב", "הוֹשַׁעְיָה", "כַּד"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     (words.drop 1).take 9 = ["בֶּאֱמֶת", "בְּיַיִן", "הִתִּירוּ", "אַף", "עַל", "פִּי", "שֶׁמְמָעֵטוֹ.", "אֶלָּא", "שֶׁמַּשְׁבִּיחוֹ."]) ∧
    (permittedUnder true true = true ∧ permittedUnder false i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     (words.drop 26).take 8 = ["לֹא", "שֶׁהִיטְעָתִי", "הַמִּשְׁנָה", "אֶלָּא", "דְרֵיחָא", "דְבָנִי", "מַסְרִי", "חַמְרֵיהּ."]) ∧
    (permittedUnder true false = false ∧ permittedUnder false i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.WineUnderTheBathhouse
