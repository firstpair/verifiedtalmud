import VerifiedTalmud.Catalog
/-! 8:6:1. The flag marks a gift to others. It is valid, though the Sages are displeased. The flag marks sons who did not behave properly. Then he is remembered for good. -/
namespace Talmud.WillLeavingOutTheSons
open Catalog

def words : List String := ["משנה:", "הַכּוֹתֵב", "נְכָסָיו", "לַאֲחֵרִים", "וְהִנִּיחַ", "אֶת", "בָּנָיו", "מַה", "שֶׁעָשָׂה", "עָשׂוּי", "אֲבָל", "אֵין", "רוּחַ", "חְכָמִים", "נוֹחָה", "מִמֶּנּוּ.", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר", "אִם", "לֹא", "הָיוּ", "בָנָיו", "נוֹהֲגִים", "כַּשּׁוּרָה", "זָכוּר", "לַטּוֹב."]

abbrev valid (writesToOthers : Bool) : Bool := true
abbrev praised (sonsMisbehave : Bool) : Bool := sonsMisbehave

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 16).take 5 = ["רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 7).take 9 = ["מַה", "שֶׁעָשָׂה", "עָשׂוּי", "אֲבָל", "אֵין", "רוּחַ", "חְכָמִים", "נוֹחָה", "מִמֶּנּוּ."]) ∧
    (valid w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 21).take 8 = ["אִם", "לֹא", "הָיוּ", "בָנָיו", "נוֹהֲגִים", "כַּשּׁוּרָה", "זָכוּר", "לַטּוֹב."]) ∧
    (praised s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WillLeavingOutTheSons
