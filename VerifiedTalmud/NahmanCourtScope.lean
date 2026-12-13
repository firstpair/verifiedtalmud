import VerifiedTalmud.Catalog
/-! 1:4:18. The later qualification limits the effect of the reported court decision on the five classes of sin offering. -/
namespace Talmud.NahmanCourtScope
open Catalog

def words : List String := ["נַחְמָן", "בְּרֵיהּ", "דְּרִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָנִי", "בְשֵׁם", "רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָנִי.", "חָמֵשׁ", "חַטָּאוֹת", "מֵיתוֹת", "רָצוּ", "בֵית", "דִּין", "לְבַטֵּל", "מְבַטְּלִין.", "אָמַר", "רִבִּי", "חִיָיא", "בַּר", "אָדָא.", "הָדָא", "דְאַתְּ", "אָמַר.", "שֶׁלֹּא", "יִדָּחוּ", "לְמִיתָה", "וְיִפְּלוּ", "לִנְדָבָה.", "אֲבָל", "לִיקָּרֵב", "עַל", "גַּבֵּי", "הַמִּזְבֵּחַ", "אֵין", "חַטָּאת", "מֵיתָה", "קְרֵיבָה."]

inductive Outcome where | previous | voluntary | originalAltar deriving DecidableEq
def outcome (change : Bool) := if change then Outcome.voluntary else Outcome.previous

def inPassage (p : Person) : Bool :=
  if p = «nahman-b-rebbi-samuel-b-nahmani» then decide ((words.drop 0).take 6 = ["נַחְמָן", "בְּרֵיהּ", "דְּרִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָנִי"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 6).take 5 = ["בְשֵׁם", "רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָנִי."]) else
  false

theorem possibility (c : Bool) :
    (inPassage «nahman-b-rebbi-samuel-b-nahmani» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 11).take 8 = ["חָמֵשׁ", "חַטָּאוֹת", "מֵיתוֹת", "רָצוּ", "בֵית", "דִּין", "לְבַטֵּל", "מְבַטְּלִין."] ∧
     (words.drop 27).take 5 = ["שֶׁלֹּא", "יִדָּחוּ", "לְמִיתָה", "וְיִפְּלוּ", "לִנְדָבָה."]) ∧
    (outcome c = .voluntary ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem limit (c : Bool) :
    (inPassage «nahman-b-rebbi-samuel-b-nahmani» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 32).take 9 = ["אֲבָל", "לִיקָּרֵב", "עַל", "גַּבֵּי", "הַמִּזְבֵּחַ", "אֵין", "חַטָּאת", "מֵיתָה", "קְרֵיבָה."]) ∧
    (outcome c ≠ .originalAltar) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.NahmanCourtScope
