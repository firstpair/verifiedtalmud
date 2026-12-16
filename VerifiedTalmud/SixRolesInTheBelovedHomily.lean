import VerifiedTalmud.Catalog
/-! 53a:19. Rabbi Ezra’s gloss spanning 53a and 53b assigns the builder to Solomon, the ancestor to Abraham, and the territory to the tribe of Benjamin. Son denotes descent here. The final beneficiaries are Israel. Each slot has a distinct referent despite the repeated word for beloved. -/
namespace Talmud.SixRolesInTheBelovedHomily
open Catalog

def words : List String := ["יבא", "ידיד", "בן", "ידיד", "ויבנה", "ידיד", "לידיד", "בחלקו", "של", "ידיד", "ויתכפרו", "בו", "ידידים"]

abbrev roles718 := ["Solomon", "Abraham", "Temple", "God", "Benjamin", "Israel"]

def inPassage (p : Person) : Bool :=
  if p = «king-solomon» then decide ((words.drop 1).take 1 = ["ידיד"]) else
  if p = «abraham» then decide ((words.drop 3).take 1 = ["ידיד"]) else
  if p = «benjamin» then decide ((words.drop 9).take 1 = ["ידיד"]) else
  false

theorem textualCase  :
    (inPassage «king-solomon» = true ∧
     inPassage «abraham» = true ∧
     inPassage «benjamin» = true ∧
     (words.drop 0).take 10 = ["יבא", "ידיד", "בן", "ידיד", "ויבנה", "ידיד", "לידיד", "בחלקו", "של", "ידיד"]) ∧
    (roles718.take 2 = ["Solomon", "Abraham"] ∧ (roles718.drop 2).take 3 = ["Temple", "God", "Benjamin"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «king-solomon» = true ∧
     inPassage «abraham» = true ∧
     inPassage «benjamin» = true ∧
     (words.drop 10).take 3 = ["ויתכפרו", "בו", "ידידים"]) ∧
    (roles718.drop 5 = ["Israel"] ∧ roles718.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SixRolesInTheBelovedHomily
