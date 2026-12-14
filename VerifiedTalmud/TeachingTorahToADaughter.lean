import VerifiedTalmud.Catalog
/-! 1:1:4. The first flag marks following Ben Azzai and the second a daughter. Ben Azzai obliges a father to teach his daughter Torah, so that she knows merit may suspend the punishment. His teaching follows not Ben Azzai; without Ben Azzai’s view there is no such obligation. -/
namespace Talmud.TeachingTorahToADaughter
open Catalog

def words : List String := ["אַתָיָא", "דְרִבִּי", "לָעְזָר", "בֶּן", "עֲזַרְיָה", "דְּלָא", "כְּבֶן", "עַזַּאי.", "דְּתַנִּינָן", "תַּמָּן.", "מִכָּאן", "אוֹמֵר", "בֶּן", "עַזַּאי.", "חַיָיב", "אָדָם", "לְלַמֵּד", "אֶת", "בִּתּוֹ", "תּוֹרָה", "שֶׁאִם", "תִּשְׁתֶּה", "תֵּדַע", "שֶׁהַזְּכוּת", "תּוֹלָה", "לָהּ."]

abbrev obligedToTeach (followsBenAzzai daughter : Bool) := followsBenAzzai && daughter

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 1).take 4 = ["דְרִבִּי", "לָעְזָר", "בֶּן", "עֲזַרְיָה"]) else
  if p = «shimon-b-azzai» then decide ((words.drop 10).take 4 = ["מִכָּאן", "אוֹמֵר", "בֶּן", "עַזַּאי."]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     (words.drop 14).take 6 = ["חַיָיב", "אָדָם", "לְלַמֵּד", "אֶת", "בִּתּוֹ", "תּוֹרָה"]) ∧
    (obligedToTeach true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (b d : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     (words.drop 0).take 8 = ["אַתָיָא", "דְרִבִּי", "לָעְזָר", "בֶּן", "עֲזַרְיָה", "דְּלָא", "כְּבֶן", "עַזַּאי."]) ∧
    (obligedToTeach false d = false ∧ obligedToTeach b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

end Talmud.TeachingTorahToADaughter
