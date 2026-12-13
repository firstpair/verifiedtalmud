import VerifiedTalmud.Catalog
/-! 2:1:4. Against the suggestion that overlap permits omitting one paragraph, Rabbi Ila assigns distinct audiences. Full coverage under that assignment requires keeping both. If paragraph order is exchanged, the assignments to study and practice change precisely when the selection contains only one paragraph. -/
namespace Talmud.TwoParagraphsOfShema
open Catalog

def words : List String := ["מַה", "בֵּין", "פֶּרֶק", "רִאשׁוֹן", "וּמַה", "בֵּין", "פֶּרֶק", "שֵׁנִי.", "אָמַר", "רִבִּי", "חֲנִינָא", "כָּל", "מָה", "שֶׁכָּתוּב", "בְּזֶה", "כָּתוּב", "בְּזֶה.", "מֵעַתָּה", "לֹא", "יִקְרָא", "אֶלָּא", "אֶחָד.", "אָמַר", "רִבִּי", "עִילָּא", "הָרִאשׁוֹן", "לְיָחִיד", "וְהַשֵּׁנִי", "לְצִיבּוּר.", "וְהָרִאשׁוֹן", "לְתַלְמוּד.", "וְהַשֵּׁנִי", "לְמַעֲשֶׂה."]

def roles (first second : Bool) := (first, second)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 9).take 2 = ["רִבִּי", "חֲנִינָא"]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 23).take 2 = ["רִבִּי", "עִילָּא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 11).take 6 = ["כָּל", "מָה", "שֶׁכָּתוּב", "בְּזֶה", "כָּתוּב", "בְּזֶה."] ∧
     (words.drop 17).take 5 = ["מֵעַתָּה", "לֹא", "יִקְרָא", "אֶלָּא", "אֶחָד."] ∧
     (words.drop 25).take 4 = ["הָרִאשׁוֹן", "לְיָחִיד", "וְהַשֵּׁנִי", "לְצִיבּוּר."]) ∧
    (roles a b = (true,true) ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 29).take 4 = ["וְהָרִאשׁוֹן", "לְתַלְמוּד.", "וְהַשֵּׁנִי", "לְמַעֲשֶׂה."]) ∧
    (roles a b ≠ roles b a ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoParagraphsOfShema
