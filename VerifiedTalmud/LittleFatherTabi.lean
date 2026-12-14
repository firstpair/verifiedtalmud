import VerifiedTalmud.Catalog
/-! 1:4:4. The first flag marks a slave, the second the exceptional slaves of Rabban Gamliel’s house. One does not call slaves so. The flags are as above. They called their slaves “little father Tabi” and “little mother Tabitha”. Rabban Gamliel is taken to be Rabban Gamliel of Yavneh, Tabi’s master. -/
namespace Talmud.LittleFatherTabi
open Catalog

def words : List String := ["תַּנֵּי.", "הָעֲבָדִים", "וְהַשְּׁפָחוֹת", "אֵין", "קוֹרִין", "אוֹתָן", "אַבָּא", "פְלוֹנִי", "וְאִימָּא", "פְלוֹנִית.", "שֶׁלְּבֵית", "רַבָּן", "גַּמְלִיאֵל", "הָיוּ", "קוֹרִין", "לְעַבְדֵּיהֶן", "וּלְשִׁפְחוֹתֵיהֶן", "אַבָּא", "טָבִי", "וְאִמָּה", "טָבִיתָא."]

abbrev mayCallAbba (slave exceptional : Bool) := !slave || exceptional

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 10).take 3 = ["שֶׁלְּבֵית", "רַבָּן", "גַּמְלִיאֵל"]) else
  if p = «tavi» then decide ((words.drop 17).take 2 = ["אַבָּא", "טָבִי"]) else
  if p = «tabitha-of-rabban-gamliel» then decide ((words.drop 19).take 2 = ["וְאִמָּה", "טָבִיתָא."]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «tavi» = true ∧
     inPassage «tabitha-of-rabban-gamliel» = true ∧
     (words.drop 1).take 9 = ["הָעֲבָדִים", "וְהַשְּׁפָחוֹת", "אֵין", "קוֹרִין", "אוֹתָן", "אַבָּא", "פְלוֹנִי", "וְאִימָּא", "פְלוֹנִית."]) ∧
    (mayCallAbba true false = false ∧ mayCallAbba false e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «tavi» = true ∧
     inPassage «tabitha-of-rabban-gamliel» = true ∧
     (words.drop 10).take 11 = ["שֶׁלְּבֵית", "רַבָּן", "גַּמְלִיאֵל", "הָיוּ", "קוֹרִין", "לְעַבְדֵּיהֶן", "וּלְשִׁפְחוֹתֵיהֶן", "אַבָּא", "טָבִי", "וְאִמָּה", "טָבִיתָא."]) ∧
    (mayCallAbba true true = true ∧ mayCallAbba false e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.LittleFatherTabi
