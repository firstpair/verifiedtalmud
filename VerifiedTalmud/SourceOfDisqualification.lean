import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 8:2:3. Rabbi Yose ben Abun explains the wider opinion through the same analogy used for the narrower opinion.
MODEL: Compare scope only for the stated condition. The second reading adds natural origin rather than removing human origin.
-/
namespace Talmud.SourceOfDisqualification
open Catalog

def test (v : Person) (h a : Prop) := v=«rebbi-yose-b-rebbu-abun» ∧ (h ∨ a)

def attribution3 : List String := ["פְּצוּעַ.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "בִּידֵי", "אָדָם", "פָּסוּל", "בִּידֵי", "שָׁמַיִם", "כָּשֵּׁר.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "בֵּין", "בִּידֵי", "אָדָם", "בֵין", "בִּידֵי", "שָׁמַיִם", "פָּסוּל.", "מָּאן", "דְּאָמַר.", "בִּידֵי", "אָדָם", "פָּסוּל", "בִּידֵי", "שָׁמַיִם", "כָּשֵּׁר.", "יְלִיף", "לָהּ", "מִמַּמְזֵר.", "לֹא", "יָבֹא", "מַמְזֵר.", "לא", "יָבוֹא", "פְצוּעַ", "דַּכָּא.", "מַה", "מַמְזֵר", "בִּידֵי", "אָדָם", "אַף", "פְּצוּעַ", "דַכָּא", "בִידֵי", "אָדָם.", "מָּאן", "דְּאָמַר.", "בֵּין", "בִּידֵי", "אָדָם", "בֵין", "בִּידֵי", "שָׁמַיִם", "פָּסוּל.", "מְנָן", "לֵיהּ.", "אָמַר", "רִבִּי", "מָנָא.", "מֵהָכָא.", "לא", "יָבוֹא", "פְצוּעַ", "דַּכָּא", "לְעוֹלָם.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "עוֹד", "הוּא", "יְלִיף", "לָהּ", "מִמַּמְזֵר.", "לֹא", "יָבֹא", "מַמְזֵר.", "לא", "יָבוֹא", "פְצוּעַ", "דַּכָּא.", "מַה", "מַמְזֵר", "בִידֵי", "שָׁמַיִם.", "אַף", "פְּצוּעַ", "דַכָּא", "בִידֵי", "שָׁמַיִם.", "וּמַמְזֵר", "בִידֵי", "שָׁמַיִם.", "יְצִירָתוֹ", "בִידֵי", "שָׁמַיִם.", "הֲווֹן", "בָּעֵיי", "מֵימַר.", "מָּאן", "דְּאָמַר.", "בִּידֵי", "אָדָם", "פָּסוּל", "בִּידֵי", "שָׁמַיִם", "כָּשֵׁר.", "רִבִּי", "יִשְׁמָעֵאל", "בְּנוֹ", "שֶׁלְּרִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָה.", "מָּאן", "דְּאָמַר.", "בֵּין", "בִּידֵי", "אָדָם", "בֵין", "בִּידֵי", "שָׁמַיִם", "פָּסוּל", "כְּרַבָּנִן.", "אָמַר", "רִבִּי", "אָחָא", "בַּר", "פַּפַּי", "קוֹמֵי", "רִבִּי", "זְעִירָה.", "כּוּלָּהּ", "דְּרַבָּנִן.", "הֲרֵי", "שֶׁעָלַת", "חַטָּטִין", "מְחָכֵּךְ", "בָּהּ", "אוֹ", "מַסַּיָית.", "וַהֲרֵי", "הוּא", "בִידֵי", "אָדָם", "כְּמִי", "שֶׁהוּא", "בִידֵי", "שָּׁמַיִם."]

def participant (p : Person) : Bool :=
  if p = «mana-disqualification» then decide ((attribution3.drop 59).take 2 = ["רִבִּי", "מָנָא."]) else
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((attribution3.drop 110).take 7 = ["רִבִּי", "יִשְׁמָעֵאל", "בְּנוֹ", "שֶׁלְּרִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָה."]) else
  if p = «rabbi-yohanan-b-berokah» then decide ((attribution3.drop 113).take 4 = ["שֶׁלְּרִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָה."]) else
  if p = «rebbi-ahai-b-pappaios» then decide ((attribution3.drop 128).take 4 = ["רִבִּי", "אָחָא", "בַּר", "פַּפַּי"]) else
  if p = «rav-zera» then decide ((attribution3.drop 133).take 2 = ["רִבִּי", "זְעִירָה."]) else
  false

theorem criterion (h a : Prop) :
    (participant «mana-disqualification» = true ∧
     participant «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     participant «rabbi-yohanan-b-berokah» = true ∧
     participant «rebbi-ahai-b-pappaios» = true ∧
     participant «rav-zera» = true) ∧
    (test «rebbi-yose-b-rebbu-abun» h a ∧ ¬h ↔ a ∧ ¬h) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (h a : Prop) :
    (participant «mana-disqualification» = true ∧
     participant «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     participant «rabbi-yohanan-b-berokah» = true ∧
     participant «rebbi-ahai-b-pappaios» = true ∧
     participant «rav-zera» = true) ∧
    (test «rebbi-yose-b-rebbu-abun» h a ∧ test «rebbi-yose-b-rebbu-abun» h (¬a) ↔ h) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.SourceOfDisqualification
