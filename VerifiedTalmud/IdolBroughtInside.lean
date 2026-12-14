import VerifiedTalmud.Catalog
/-! 3:7:3. Record the attribution stated in the line. Rabbi’s view gives two kinds and the mishna three. The paragraph resolves it by separating a temporary case from a lasting one. -/
namespace Talmud.IdolBroughtInside
open Catalog

def words : List String := ["רִבִּי", "אִילָא", "בְשֵׁם", "רִבִּי", "לָעְזָר.", "וְהוּא", "שֶׁהִכְנִיס", "לְתוֹכוֹ", "עֲבוֹדָה", "זָרָה.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "שְׁנֵי", "בָתִּים", "הֵן.", "וְהָתַנִּינָן.", "ג׳", "בָּתִּים.", "כָּאן", "לְשָׁעָה", "וְכָאן", "לִשְׁהוֹת."]

abbrev citedFrom (p : Person) : Option Person := if p = «rabbi-ila-jerusalem» then some «rabbi-elazar-b-pedat» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 1).take 1 = ["אִילָא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 4).take 1 = ["לָעְזָר."]) else
  if p = «rabi» then decide ((words.drop 12).take 1 = ["דְּרִבִּי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 5 = ["רִבִּי", "אִילָא", "בְשֵׁם", "רִבִּי", "לָעְזָר."]) ∧
    (citedFrom «rabbi-ila-jerusalem» = some «rabbi-elazar-b-pedat») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r m : Nat) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 13).take 3 = ["שְׁנֵי", "בָתִּים", "הֵן."]) ∧
    (r = 2 → m = 3 → r < m ∧ m - r = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.IdolBroughtInside
