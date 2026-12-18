import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.NorthernParity
open Catalog

/- SOURCE: Jerusalem Talmud Horayot 3:2:21.
MODELING: Use ordinal ranks and a cutoff supplied by the interpreter of Yose's qualification. No exact date or treatment of the Jehu dynasty is assumed. Use parity only through the supplied limit. -/

def equalRule (p : Person) (israel : Nat) (judah : Nat) (period : Nat) (limit : Nat) := p=«rebbi-yose-b-rebbu-abun» ∧ (period≤limit → ¬israel<judah ∧ ¬judah<israel)

def attribution21 : List String := ["מֶלֶךְ", "יִשְׂרָאֵל", "וּמֶלֶךְ", "יְהוּדָה", "שְׁנֵיהֶן", "שָׁוִין.", "לֹא", "זֶה", "גָדוֹל", "מִזֶּה", "וְלֹא", "זֶה", "גָדוֹל", "מִזֶּה.", "וּמַה", "טַעַם.", "וּמֶלֶךְ", "יִשְׂרָאֵל", "וּמֶלֶךְ", "יְהוּדָה", "וגו׳", "בְּגוֹרֶן.", "כִּבְגוּרֶן.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "וּבִלְחוּד", "עַד", "דְּיֵהוּא", "בֶּן", "נִמְשִׁי.", "וּמַה", "טַעַם.", "בְּנֵי", "רְבִיעִים", "יֵשְׁבוּ", "לְךָ", "עַל", "כִּסֵּא", "יִשְׂרָאֵל.", "מִיכָּן", "וָאֵילָךְ", "בְּלִיסְטַיָיא", "הָיוּ", "נוֹטְלִין", "אוֹתָהּ."]

def participant (p : Person) : Bool :=
  if p = «yehu» then decide ((attribution21.drop 30).take 3 = ["דְּיֵהוּא", "בֶּן", "נִמְשִׁי."]) else
  if p = «ahab» then decide ((attribution21.drop 16).take 4 = ["וּמֶלֶךְ", "יִשְׂרָאֵל", "וּמֶלֶךְ", "יְהוּדָה"]) else
  if p = «yehoshafat» then decide ((attribution21.drop 18).take 3 = ["וּמֶלֶךְ", "יְהוּדָה", "וגו׳"]) else
  false

theorem strictInequality (israel : Nat) (judah : Nat) (period : Nat) (limit : Nat) : (participant «yehu» = true ∧
     participant «ahab» = true ∧
     participant «yehoshafat» = true) ∧
    (equalRule «rebbi-yose-b-rebbu-abun» israel judah period limit → israel≠judah → limit<period) := by
  refine ⟨by decide, ?_⟩
  unfold equalRule at *
  grind

theorem openLaterCases (period : Nat) (limit : Nat) : (participant «yehu» = true ∧
     participant «ahab» = true ∧
     participant «yehoshafat» = true) ∧
    (limit<period → ∀ a b : Nat, equalRule «rebbi-yose-b-rebbu-abun» a b period limit) := by
  refine ⟨by decide, ?_⟩
  unfold equalRule at *
  grind

end Talmud.NorthernParity
