import VerifiedTalmud.Catalog
/-! 19a:12. Rabbi Yirmeya bar Elazar lists one entrance in the wilderness, one in the sea and one in Jerusalem. The regional counts give three altogether. If all three named regions are represented in a total of three entrances, each must be represented exactly once. -/
namespace Talmud.ThreeEntrancesInEruvin
open Catalog

def words : List String := ["ואמר", "רבי", "ירמיה", "(בר)", "אלעזר", "שלשה", "פתחים", "יש", "לגיהנם", "אחד", "במדבר", "ואחד", "בים", "ואחד", "בירושלים", "במדבר", "דכתיב", "(במדבר", "טז,", "לג)", "וירדו", "הם", "וכל", "אשר", "להם", "חיים", "שאולה"]

def entrances (desert sea city : Nat) := desert = 1 ∧ sea = 1 ∧ city = 1

def inPassage (p : Person) : Bool :=
  if p = «rebbi-jeremiah-b-eleazar» then decide ((words.drop 1).take 4 = ["רבי", "ירמיה", "(בר)", "אלעזר"]) else
  false

theorem textualCase (d s c : Nat) :
    (inPassage «rebbi-jeremiah-b-eleazar» = true ∧
     (words.drop 5).take 10 = ["שלשה", "פתחים", "יש", "לגיהנם", "אחד", "במדבר", "ואחד", "בים", "ואחד", "בירושלים"]) ∧
    (entrances d s c → d+s+c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold entrances
  omega

theorem consequence (d s c : Nat) :
    (inPassage «rebbi-jeremiah-b-eleazar» = true ∧
     (words.drop 9).take 6 = ["אחד", "במדבר", "ואחד", "בים", "ואחד", "בירושלים"]) ∧
    (d+s+c = 3 → 0 < d → 0 < s → 0 < c → entrances d s c) := by
  refine ⟨by decide, ?_⟩
  unfold entrances
  omega

end Talmud.ThreeEntrancesInEruvin
