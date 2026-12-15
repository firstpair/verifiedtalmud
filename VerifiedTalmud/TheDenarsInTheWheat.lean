import VerifiedTalmud.Catalog
/-! 2:5:4. Distinguish the purchased wheat from the discovered purse. Record the narrative without asserting a general obligation. Among the two objects mentioned, only the discovered one is described as returned before the expression of praise. -/
namespace Talmud.TheDenarsInTheWheat
open Catalog

def words : List String := ["וְיֵידָא", "אָמְרָה", "דָא.", "רִבִּי", "חֲנִינָה", "מִשְׁתָּעֵי", "הָדֵין", "עוֹבְדָא.", "רַבָּנִין", "סַבַּיָיא", "זְבָנִין", "חַד", "כְּרִי", "דְחִיטִּין", "מֵאִילֵּין", "דְּאיסרטוס", "וְאַשְׁכְּחוֹן", "בֵּיהּ", "חָדָא", "צְרָרָא", "דְדֵינָרֵי", "וַחֲזְרוֹנֵיהּ", "לְהוֹן.", "אָמְרִין.", "בְּרִיךְ", "אֱלָהֵהוֹן", "דִּיהוּדָאֵי."]

inductive Item where | wheat | coins deriving DecidableEq
abbrev purchased (x : Item) := x == .wheat
abbrev returned (x : Item) := x == .coins

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 3).take 2 = ["רִבִּי", "חֲנִינָה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 8).take 6 = ["רַבָּנִין", "סַבַּיָיא", "זְבָנִין", "חַד", "כְּרִי", "דְחִיטִּין"] ∧
     (words.drop 16).take 7 = ["וְאַשְׁכְּחוֹן", "בֵּיהּ", "חָדָא", "צְרָרָא", "דְדֵינָרֵי", "וַחֲזְרוֹנֵיהּ", "לְהוֹן."]) ∧
    (purchased .wheat = true ∧ returned .coins = true ∧ purchased .coins = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x : Item) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 16).take 7 = ["וְאַשְׁכְּחוֹן", "בֵּיהּ", "חָדָא", "צְרָרָא", "דְדֵינָרֵי", "וַחֲזְרוֹנֵיהּ", "לְהוֹן."] ∧
     (words.drop 24).take 3 = ["בְּרִיךְ", "אֱלָהֵהוֹן", "דִּיהוּדָאֵי."]) ∧
    (returned x = true ↔ purchased x = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.TheDenarsInTheWheat
