import VerifiedTalmud.Catalog
/-! 4:12:4. Count valid acts within the same household. Zero acts leave the bond in place. Compare the two routes to discharging the household obligation. -/
namespace Talmud.OneReleasePerLevirateHouse
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "בָּא", "בַּר", "זַבְדָּא.", "כְּתִיב", "וְנִקְרָא", "שְׁמוֹ", "בְיִשְׂרָאֵל", "בֵּית", "חֲלוּץ", "הַנָּעַל.", "בַּיִת", "שֶׁהוּא", "נִיתָּר", "בַּחֲלִיצָה", "אַחַת.", "אַף", "בְּבִיאָה", "כֵן.", "חֲלִיצָה", "פוֹטֵר", "וּבִיאָה", "פוֹטֵר.", "[כְּמָה]", "דְאַתְּ", "אָמַר", "בַּחֲלִיצָה", "כֵּן", "אַתְּ", "אָמַר", "בְּבִיאָה."]

abbrev released (strippings unions : Nat) := 0 < strippings + unions

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-zavida» then decide ((words.drop 1).take 4 = ["רִבִּי", "בָּא", "בַּר", "זַבְדָּא."]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rebbi-abba-b-zavida» = true ∧
     (words.drop 12).take 5 = ["בַּיִת", "שֶׁהוּא", "נִיתָּר", "בַּחֲלִיצָה", "אַחַת."]) ∧
    (released n 0 ↔ 1 ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold released; omega

theorem consequence (n : Nat) :
    (inPassage «rebbi-abba-b-zavida» = true ∧
     (words.drop 17).take 7 = ["אַף", "בְּבִיאָה", "כֵן.", "חֲלִיצָה", "פוֹטֵר", "וּבִיאָה", "פוֹטֵר."]) ∧
    (released 0 1 ∧ (released n 0 ↔ released 0 n)) := by
  refine ⟨by decide, ?_⟩
  unfold released; omega

end Talmud.OneReleasePerLevirateHouse
