import VerifiedTalmud.Catalog
/-! 9:7:6. A man cannot bequeath an oath to his son. The first flag says the father compromised his document; the second that he did so in court. The comment is attributed to Rebbi Avin, a name several Sages bear, and he is not modeled. Compromised outside court the son collects; compromised in court he does not. Rav Ḥisda asks whether walking those two steps should cost him. -/
namespace Talmud.DocumentCompromisedInCourt
open Catalog

def words : List String := ["נִתְחַיֵיב", "אָבִיו", "שְׁבוּעָה", "בְּבֵית", "דִּין", "וּמֵת", "אֵין", "בְּנוֹ", "גוֹבֶה.", "דִּלֹ", "כֶן", "מָה", "אֲנָן", "אָמְרִין.", "וְיֵשׁ", "אָדָם", "מוֹרִישׁ", "שְׁבוּעָתוֹ", "לִבְנוֹ.", "אָמַר", "רִבִּי", "אָבִין.", "אַתְּ", "אָמַרְתְּ.", "פָּגַם", "אָבִיו", "שְׁטָרוֹ", "בְּבֵית", "דִּין", "אֵין", "בְּנוֹ", "גוֹבֶה.", "רַב", "חִסְדָּא", "בְּעָא.", "בְּגִין", "דַּהֲלַךְ", "אִילֵּין", "תַּרְתֵּי", "פְסִיעָתָא", "הוּא", "מַפְסִיד.", "אִילּוּ", "פְגָמוֹ", "חוּץ", "לְבֵית", "דִּין", "אַתְּ", "אֲמַר.", "גּוֹבֶה.", "מִפְּנֵי", "שֶׁפְּגָמוֹ", "בְּבֵית", "דִּין", "אַתְּ", "אֲמַר.", "אֵינוֹ", "גוֹבֶה."]

abbrev sonCollects (fatherCompromised inCourt : Bool) := !(fatherCompromised && inCourt)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 32).take 3 = ["רַב", "חִסְדָּא", "בְּעָא."]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 14).take 5 = ["וְיֵשׁ", "אָדָם", "מוֹרִישׁ", "שְׁבוּעָתוֹ", "לִבְנוֹ."]) ∧
    (sonCollects true c = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 35).take 7 = ["בְּגִין", "דַּהֲלַךְ", "אִילֵּין", "תַּרְתֵּי", "פְסִיעָתָא", "הוּא", "מַפְסִיד."]) ∧
    (sonCollects true false = true ∧ sonCollects false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.DocumentCompromisedInCourt
