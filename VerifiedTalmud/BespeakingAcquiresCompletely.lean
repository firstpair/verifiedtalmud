import VerifiedTalmud.Catalog
/-! 2:1:5. The first flag marks Rebbi Eleazar ben Arakh’s view (rabbi-elazar-b-arakh), the second that the levir bespoke her. He learns it from “and take her as wife”, the expression of betrothal; the anonymous teaching before it holds that bespeaking is not final. “You are betrothed to me by money or money’s worth”: two means (means = 2). -/
namespace Talmud.BespeakingAcquiresCompletely
open Catalog

def words : List String := ["רִבִּי", "לָעְזָר", "בֶּן", "עֲרָךְ", "אוֹמֵר.", "הַמַּאֲמָר", "קוֹנֶה", "קִנְיָין", "גָּמוּר", "בִּיבָמָה.", "מַה", "טַעֲמָא", "דְּרִבִּי", "לָעְזָר", "בֶּן", "עֲרָךְ.", "וּלְקָחָהּ", "לוֹ", "לְאִשָּׁה.", "הֲרֵי", "הִיא", "כְקִידּוּשֵׁי", "אִשָּׁה.", "מַה", "קִידּוּשֵׁי", "אִשָּׁה", "קוֹנִין", "קִנְיָין", "גָּמוּר.", "אַף", "הַמַּאֲמָר", "קוֹנֶה", "קִנְיָין", "גָּמוּר", "בִּיבָמָה.", "אֵי", "זוֹ", "הִיא", "מַּאֲמָר", "בִּיבָמָה.", "הֲרֵי", "אַתְּ", "מְקוּדֶּשֶׁת", "לִי", "בְּכֶסֶף", "וּבְשָׁוֶה", "כֶסֶף."]

abbrev acquires (arakhView bespoken : Bool) : Bool := arakhView && bespoken
abbrev means : Nat := 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-arakh» then decide ((words.drop 11).take 5 = ["טַעֲמָא", "דְּרִבִּי", "לָעְזָר", "בֶּן", "עֲרָךְ."]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-elazar-b-arakh» = true ∧
     (words.drop 5).take 5 = ["הַמַּאֲמָר", "קוֹנֶה", "קִנְיָין", "גָּמוּר", "בִּיבָמָה."]) ∧
    (acquires a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-arakh» = true ∧
     (words.drop 40).take 7 = ["הֲרֵי", "אַתְּ", "מְקוּדֶּשֶׁת", "לִי", "בְּכֶסֶף", "וּבְשָׁוֶה", "כֶסֶף."]) ∧
    (means = 2 ∧ acquires true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BespeakingAcquiresCompletely
