import VerifiedTalmud.Catalog
/-! 120b:15. Two Amoraim, Rav Huna and Rav Ḥisda, each give one reason (suspected priests, lazy priests); the text does not say which holds which. The flag is the egg-bulk view; the numbers are the amount, an olive-bulk and an egg-bulk in one unit. Since an olive-bulk is not larger than an egg-bulk, whatever defiles hands on the egg-bulk view also defiles on the olive-bulk view. -/
namespace Talmud.SuspectedOrLazyPriests
open Catalog

def words : List String := ["הפיגול", "והנותר", "מטמא", "את", "הידים", "וכו:", "רב", "הונא", "ורב", "חסדא", "חד", "אמר", "משום", "חשדי", "כהונה", "וחד", "אמר", "משום", "עצלי", "כהונה", "חד", "אמר", "כזית", "וחד", "אמר", "כביצה"]

abbrev disputants : List Person := [«rav-huna», «rav-chisda»]
abbrev defiles (eggView : Bool) (amount olive egg : Nat) : Bool := decide ((if eggView then egg else olive) ≤ amount)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 6).take 2 = ["רב", "הונא"]) else
  if p = «rav-chisda» then decide ((words.drop 8).take 2 = ["ורב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 10).take 10 = ["חד", "אמר", "משום", "חשדי", "כהונה", "וחד", "אמר", "משום", "עצלי", "כהונה"]) ∧
    (disputants.length = 2 ∧ «rav-huna» ∈ disputants ∧ «rav-chisda» ∈ disputants) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a o e : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 20).take 6 = ["חד", "אמר", "כזית", "וחד", "אמר", "כביצה"]) ∧
    (o ≤ e → defiles true a o e = true → defiles false a o e = true) := by
  refine ⟨by decide, ?_⟩
  simp [defiles]
  omega

end Talmud.SuspectedOrLazyPriests
