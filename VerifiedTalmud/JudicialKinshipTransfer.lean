import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 4:1:15. Rabbi Ishmael excludes kinship to either party, and the continuation transfers a restriction to witnesses.
MODEL: Track kinship of judges to the accused and injured party and of witnesses to the accused. The flag includes the additional witness test without ascribing the entire continuation to Ishmael.
-/
namespace Talmud.JudicialKinshipTransfer
open Catalog

def test (v : Person) (a b c t : Prop) := v=«rabbi-yishmael-b-elisha» ∧ (¬a ∧ ¬b ∧ (t → ¬c))

def attribution15 : List String := ["כְּרִבִּי", "יִשְׁמָעֵאל.", "תַּנֵּי", "רִבִּי", "יִשְׁמָעֵאל.", "וְשָׁפְטוּ", "הָעֵדָה", "בֵּין", "הַמַּכֶּה", "וגו׳.", "שֶׁלֹּא", "תְהֵא", "הָעֵדָה", "קְרוֹבָה", "לֹא", "לַמַּכֶּה", "וְלֹא", "לַמּוּכֶּה.", "אָמַר", "רִבִּי", "יוֹסֵי.", "אִם", "אוֹמֵר", "אַתְּ", "כֵּן", "קְרוֹבִין", "לַנִּיכֶּה", "נִמְצְאוּ", "בֵית", "דִּין", "גּוֹאֲלֵי", "הַדָּם.", "מִיכָּן", "שֶׁלֹּא", "יְהוּ", "הַדַּיָינִין", "קְרוֹבִין", "לַנִּידּוֹנִין.", "וּמְנַיִין", "שֶׁלֹּא", "יְהוּ", "הָעֵדִים", "קְרוֹבִים", "לַנִּידּוֹנִין.", "אָמְרָה", "תוֹרָה.", "הֲרוֹג", "עַל", "פִּי", "עֵדִים.", "הֲרוֹג", "עַל", "פִּי", "מַטִּין.", "מַה", "הַדַּיָינִין", "אֵינָן", "קְרוֹבִין", "לַנִּידּוֹנִין", "אַף", "הָעֵדִים", "כֵּן.", "מְנַיִין", "שֶׁלֹּא", "יְהוּ", "הָעֵדִים", "קְרוֹבִין", "זֶה", "לָזֶה.", "הַגַּע", "עַצְמָךְ", "שֶׂהוּזְמוּ", "לֹא", "מִפִּיהֶן", "הֵן", "נֶהֱרָגִין."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((attribution15.drop 19).take 2 = ["רִבִּי", "יוֹסֵי."]) else
  false

theorem criterion (a b c : Prop) :
    (participant «rabbi-yose-b-zevida» = true) ∧
    (test «rabbi-yishmael-b-elisha» a b c False ∧ ¬test «rabbi-yishmael-b-elisha» a b c True ↔ ¬a ∧ ¬b ∧ c) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (a b c : Prop) (h : ¬test «rabbi-yishmael-b-elisha» a b c True) :
    (participant «rabbi-yose-b-zevida» = true) ∧
    (test «rabbi-yishmael-b-elisha» False b c True ↔ a ∧ ¬b ∧ ¬c) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.JudicialKinshipTransfer
