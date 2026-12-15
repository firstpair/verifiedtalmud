import VerifiedTalmud.Catalog
/-! 5:4:10. The two referents are the Paschal offering and the daily offering. The list retains the order of the explanation. Removing that case leaves the daily offering explicitly represented. -/
namespace Talmud.YehudahsTwoSacrifices
open Catalog

def words : List String := ["מַה", "טַעֲמָא", "דְרִבִּי", "יוּדָה.", "דַּם", "זִבְחִי.", "דַּם", "פֶּסַח", "וְדַם", "תָּמִיד."]

inductive Offering where | paschal | daily deriving DecidableEq
abbrev scopeOfVerse := [Offering.paschal,.daily]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["דְרִבִּי", "יוּדָה."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 6 = ["דַּם", "זִבְחִי.", "דַּם", "פֶּסַח", "וְדַם", "תָּמִיד."]) ∧
    (scopeOfVerse.length = 2 ∧ scopeOfVerse.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 4 = ["דַּם", "פֶּסַח", "וְדַם", "תָּמִיד."]) ∧
    (scopeOfVerse.erase .paschal = [.daily]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YehudahsTwoSacrifices
