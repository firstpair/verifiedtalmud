import VerifiedTalmud.Catalog
/-! 1:4:4. The first account is given by a relative of Yannai. A deposit here means coins held for the father. Following the bracketed reading translated as repayment, the visitor does not treat the money as a deposit owed to his family. -/
namespace Talmud.YannaisRelativeAndTheCoins
open Catalog

def words : List String := ["חַד", "בַּר", "נַשׁ", "אֲתַא", "גַבֵּי", "חַד", "מִן", "קְרִיבוֹי", "דְרִבִּי", "יַנַּיי.", "אֲמַר", "לֵיהּ.", "רִבִּי.", "זְכֵה", "עִימִּי.", "אֲמַר", "לֵיהּ.", "וְלָא", "הֲוָה", "לְאָבוּךְ", "פְּרִיטִין.", "אֲמַר", "לֵיהּ.", "לָא.", "אֲמַר", "לֵיהּ.", "גַּבִּיי", "אִינוּן", "מְפַקְדִּין.", "אֲמַר", "לֵיהּ.", "שְׁמָעִית", "עֲלֵיהוֹן", "דְּאִינּוּן", "[פָרְקוֹן].", "אֲמַר", "לֵיהּ.", "כְּדַיי", "אַתְּ", "מַצְלַיָיא", "וּמִתְעַנְיָיא."]

inductive Account where | deposit | repayment deriving DecidableEq
abbrev claims := (Account.deposit, Account.repayment)
abbrev heldForFather (a : Account) := decide (a = .deposit)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 8).take 2 = ["דְרִבִּי", "יַנַּיי."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 5).take 5 = ["חַד", "מִן", "קְרִיבוֹי", "דְרִבִּי", "יַנַּיי."] ∧
     (words.drop 26).take 3 = ["גַּבִּיי", "אִינוּן", "מְפַקְדִּין."]) ∧
    (heldForFather claims.1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 31).take 4 = ["שְׁמָעִית", "עֲלֵיהוֹן", "דְּאִינּוּן", "[פָרְקוֹן]."]) ∧
    (heldForFather claims.2 = false ∧ claims.1 ≠ claims.2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YannaisRelativeAndTheCoins
