import VerifiedTalmud.Catalog
/-! 5:1:1. The first flag marks ears touching the ground, the second that the gleanings beneath were never collected; such ears are the poor’s. The first flag marks sheaves scattered by the wind, the second gleanings already collected. One estimates what gleanings they would have yielded and gives that to the poor. Rabban Shimon ben Gamliel of the Mishnah is taken as rabban-shimon-b-gamliel-(ii). -/
namespace Talmud.GleaningsUnderTheStack
open Catalog

def words : List String := ["משנה:", "גָּדִישׁ", "שֶׁלֹּא", "לוּקָט", "תַּחְתָּיו", "כָּל", "הַנּוֹגְעוֹת", "בָּאָרֶץ", "הֲרֵי", "הוּא", "שֶׁל", "עֲנִיִים.", "הָרוּחַ", "שֶׁפִּיזְּרָה", "אֶת", "הָעֳמָרִין", "אוֹמְדִין", "אוֹתָהּ", "כַּמָּה", "לֶקֶט", "הִיא", "רְאוּיָה", "לַעֲשׂוֹת", "וְנוֹתֵן", "לָעֲנִיִים.", "רַבַּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר", "נוֹתֵן", "לָעֲנִיִים", "נִפְלָה."]

abbrev forPoor (touchesGround gleaningsUncollected : Bool) : Bool := touchesGround && gleaningsUncollected
abbrev mustEstimate (windScattered collectedFirst : Bool) : Bool := windScattered && !collectedFirst

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 28).take 1 = ["גַּמְלִיאֵל"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 5).take 6 = ["כָּל", "הַנּוֹגְעוֹת", "בָּאָרֶץ", "הֲרֵי", "הוּא", "שֶׁל"]) ∧
    (forPoor true u = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 12).take 6 = ["הָרוּחַ", "שֶׁפִּיזְּרָה", "אֶת", "הָעֳמָרִין", "אוֹמְדִין", "אוֹתָהּ"]) ∧
    (mustEstimate true false = true ∧ mustEstimate false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.GleaningsUnderTheStack
