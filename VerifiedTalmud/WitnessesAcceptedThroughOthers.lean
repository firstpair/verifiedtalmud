import VerifiedTalmud.Catalog
/-! 7:3:3. Group 0 is the witnesses to the theft, group 1 the witnesses to the slaughter. The group that comes later, through whom the earlier one is accepted, pays. In his version the witnesses to the slaughter came first and were not accepted, so the theft witnesses come later. -/
namespace Talmud.WitnessesAcceptedThroughOthers
open Catalog

def words : List String := ["עַד", "כְּדוֹן", "בְּשֶׁבָּאוּ", "עֵידֵי", "גְנֵיבָה", "וְעֵדֵי", "טְבִיחָה", "כְּאַחַת.", "בָּאוּ", "עֵידֵי", "גְנֵיבָה", "וְלֹא", "קִיבְּלוּם", "וְאַחַר", "כָּךְ", "בָּעוּ", "עֵידֵי", "טְבִיחָה.", "אָמְרִין", "לָהֶן.", "הֲווּ", "יוֹדְעִין", "שֶׁכְּבָר", "בָּאוּ", "עֵידֵי", "גְנֵיבָה", "וְלֹא", "קִיבַּלְנוּם", "וְעַל", "יְדֵיכֶם", "אָנוּ", "מְקַבְּלִין", "אוֹתָן.", "נִמְצְאוּ", "עֵידֵי", "טְבִיחָה", "זוֹמְמִין", "מְשַׁלְּמִין", "עַל", "יְדֵי", "עֵידֵי", "גְנֵיבָה.", "רִבִּי", "חִזְקִיָּה", "לֹא", "מַר", "כֵּן", "אֶלָּא.", "עַד", "כְּדוֹן", "בְּשֶׁבָּאוּ", "עֵידֵי", "גְנֵיבָה", "וְעֵידֵי", "טְבִיחָה", "כְּאַחַת.", "בָּאוּ", "עֵידֵי", "טְבִיחָה", "וְלֹא", "קִיבְּלוּ", "אוֹתָן", "וְאַחַר", "כָּךְ", "בָּעוּ", "עֵידֵי", "גְנֵיבָה.", "אוֹמְרִין", "לוֹהֶן.", "הֲווּ", "יוֹדְעִין", "שֶׁכְּבָר", "בָּאוּ", "עֵידֵי", "טְבִיחָה", "וְלֹא", "קִיבַּלְנוּם", "וְעַל", "יְדֵיכֶם", "אָנוּ", "מְקַבְּלִין", "אוֹתָן.", "וְנִמְצְאוּ", "זוֹמְמִין", "עֵידֵי", "גְנֵיבָה.", "מְשַׁלְּמִין", "עַל", "יְדֵי", "עֵידֵי", "טְבִיחָה."]

def laterGroup (hizqiahVersion : Bool) : Nat := if hizqiahVersion then 0 else 1
abbrev paysForBoth (group : Nat) (hizqiahVersion : Bool) : Bool := group == laterGroup hizqiahVersion

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hizkiyah» then decide ((words.drop 42).take 2 = ["רִבִּי", "חִזְקִיָּה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-hizkiyah» = true ∧
     (words.drop 34).take 4 = ["עֵידֵי", "טְבִיחָה", "זוֹמְמִין", "מְשַׁלְּמִין"]) ∧
    (paysForBoth 1 false = true ∧ paysForBoth 0 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-hizkiyah» = true ∧
     (words.drop 42).take 5 = ["רִבִּי", "חִזְקִיָּה", "לֹא", "מַר", "כֵּן"]) ∧
    (paysForBoth 0 true = true ∧ paysForBoth 1 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WitnessesAcceptedThroughOthers
