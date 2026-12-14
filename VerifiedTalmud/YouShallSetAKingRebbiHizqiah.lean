import VerifiedTalmud.Catalog
/-! 2:6:14. Whether he was the head of the Jews; he said yes. The first flag says the verse reads tasim, “you shall set”, the second that the person is the head of the Jews. It does not say “I shall set” but “you shall set”, so you appoint him over yourselves. The Samaritan is unnamed. -/
namespace Talmud.YouShallSetAKingRebbiHizqiah
open Catalog

def words : List String := ["רִבִּי", "חִזְקִיָּה", "הֲוָה", "מְהַלֵּךְ", "בְּאוֹרְחָא.", "פָּגַע", "בֵּיהּ", "חַד", "כּוּתִי.", "אֲמַר", "לֵיהּ.", "רִבִּי.", "אַתְּ", "הוּא", "רַבְהוֹן", "דִּיהוּדָאֵי.", "אֲמַר", "לֵיהּ.", "אִין.", "אֲמַר", "לֵיהּ.", "חֲמִי", "מַה", "כְתִיב", "שׂוֹם", "תָּשִׂים", "עָלֶיךָ", "מֶלֶךְ.", "אָשִׂים", "אֵין", "כְּתִיב", "אֶלָּא", "תָּשִׂים.", "דְּאַתְּ", "שָׁוִי", "עֲלָךְ."]

abbrev selfAppointed (writtenTasim headOfJews : Bool) : Bool := writtenTasim && headOfJews

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hizkiyah» then decide ((words.drop 0).take 4 = ["רִבִּי", "חִזְקִיָּה", "הֲוָה", "מְהַלֵּךְ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-hizkiyah» = true ∧
     (words.drop 12).take 3 = ["אַתְּ", "הוּא", "רַבְהוֹן"]) ∧
    (selfAppointed false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-hizkiyah» = true ∧
     (words.drop 28).take 4 = ["אָשִׂים", "אֵין", "כְּתִיב", "אֶלָּא"]) ∧
    (selfAppointed true true = true ∧ selfAppointed t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.YouShallSetAKingRebbiHizqiah
