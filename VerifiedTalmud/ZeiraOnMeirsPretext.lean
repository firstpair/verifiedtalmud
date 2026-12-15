import VerifiedTalmud.Catalog
/-! 11:7:2. Rebbi Ze‘ira gives Rebbi Meïr’s reason: it is a pretext, the husband wanting her to vow so that he may divorce her. The function maps the explainer to the Tanna explained; the flags mark a wish to divorce and the freedom to divorce at once. He could have divorced her on the first occasion, so a man free to divorce at once needs no pretext. -/
namespace Talmud.ZeiraOnMeirsPretext
open Catalog

def words : List String := ["הלכה:", "יוֹדֵעַ", "אֲנִי", "שֶׁיֵּשׁ", "נְדָרִים", "כול׳.", "אָמַר", "רִבִּי", "זְעִירָא.", "טַעֲמָא", "דְרִבִּי", "מֵאִיר", "עִילָּה", "הִיא", "רוֹצֶה", "שֶׁתִּדּוֹר", "וִיגָרְשֶׁנָּהּ.", "דִּלֹ", "כֵן", "הָיָה", "לוֹ", "לְגָרְשָׁהּ", "מִשָּׁעָה", "רִאשׁוֹנָה."]

abbrev pretextExplains (wantsDivorce couldDivorceAtOnce : Bool) : Bool := wantsDivorce && !couldDivorceAtOnce
abbrev reasonGivenFor (p : Person) : Person := if p = «rav-zera» then «rabbi-meir» else p

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 7).take 2 = ["רִבִּי", "זְעִירָא."]) else
  if p = «rabbi-meir» then decide ((words.drop 10).take 2 = ["דְרִבִּי", "מֵאִיר"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 12).take 5 = ["עִילָּה", "הִיא", "רוֹצֶה", "שֶׁתִּדּוֹר", "וִיגָרְשֶׁנָּהּ."]) ∧
    (reasonGivenFor «rav-zera» = «rabbi-meir» ∧ pretextExplains true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 19).take 5 = ["הָיָה", "לוֹ", "לְגָרְשָׁהּ", "מִשָּׁעָה", "רִאשׁוֹנָה."]) ∧
    (pretextExplains w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ZeiraOnMeirsPretext
